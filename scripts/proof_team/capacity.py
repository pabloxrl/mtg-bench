"""Admission control for a single active issue. Never reserve a deferred request."""
from dataclasses import dataclass, asdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


@dataclass(frozen=True)
class Resources:
    load_per_cpu: float
    memory_pressure: int  # macOS 1 normal, 2 warning, 4 critical, 0 unknown
    used_percent: float | None


@dataclass(frozen=True)
class Decision:
    workers: int
    interval: int
    reason: str


def decide(resources, pending):
    ratio, pressure, used = (resources.load_per_cpu, resources.memory_pressure,
                             resources.used_percent)
    if pressure >= 4 or ratio >= 2.5:
        return Decision(0, 0, 'critical host pressure')
    if used is not None and used >= 95:
        return Decision(0, 0, 'reserve remaining model capacity for owner')
    if used is None or used >= 85:
        if not pending:
            return Decision(0, 0, 'reserve model capacity for explicit requests')
        return Decision(1, 900 if used is not None else 600, 'limited or unknown model capacity')
    if pressure != 1 or ratio >= 1 or used >= 75:
        return Decision(1, 300 if pending else 3600, 'shared host or model pressure')
    return Decision(2, (90 if pending > 1 else 180) if pending else 1800, 'capacity available')


def percentages(record):
    values = []
    for key in ('primary','secondary'):
        bucket = (record or {}).get(key)
        if isinstance(bucket,dict):
            value = bucket.get('usedPercent',bucket.get('used_percent'))
            if type(value) in (float,int) and 0 <= value <= 100:
                values.append(value)
    return max(values,default=None)


def dashboard_usage(base, number):
    # Some Symphony builds expose null rate_limits in the API but render
    # the active worker's usedPercent in controller.log. Bound the read.
    runs = base.parent/'runs'
    try:
        log = max(runs.glob('*/controller.log'),key=lambda p:p.stat().st_mtime)
        if time.time()-log.stat().st_mtime > 300:
            return None
        with log.open('rb') as stream:
            stream.seek(max(0,os.fstat(stream.fileno()).st_size-524288))
            data=stream.read().decode(errors='replace')
        for line in reversed(data.splitlines()):
            if 'rate limits updated:' not in line or not re.search(rf'GH-{number}\b',line):
                continue
            values = [float(v) for v in re.findall(r'(?:primary|secondary) ([0-9.]+)%',line)]
            if values and all(0 <= v <= 100 for v in values):
                return max(values)
    except (OSError,ValueError):
        pass
    return None


def sample(base, number, limits):
    used=percentages(limits)
    if used is None:
        used=dashboard_usage(base,number)
    pressure=0
    if sys.platform=='darwin':
        try:
            pressure=int(subprocess.check_output(
                ['/usr/sbin/sysctl','-n','kern.memorystatus_vm_pressure_level'],
                timeout=3,stderr=subprocess.DEVNULL))
        except (ValueError,OSError,subprocess.SubprocessError):
            pass
    return Resources(round(os.getloadavg()[0]/(os.cpu_count() or 1),3),pressure,used)


def admission(directory, resources, pending, last, now):
    choice=decide(resources,pending)
    wait=max(0,last+choice.interval-now) if last is not None else 0
    report=dict(**asdict(resources),**asdict(choice),pending=pending,
                sampled_at=now,eligible_at=now+wait if choice.workers else None)
    if directory is not None:
        path=directory/'capacity.json'
        tmp=path.with_suffix('.tmp')
        tmp.write_text(json.dumps(report,indent=2)+'\n')
        tmp.replace(path)
    return 0 if wait else choice.workers
