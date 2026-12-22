"""Read privileged production Rust Debug traces; this is not a rules implementation.

The deliberately strict parser fails when the Rust debug representation changes.
Game rules are executed only by the compiled reference_trace example.
"""
import re

TOKEN = re.compile(r'\s*([A-Za-z_][A-Za-z_0-9]*|-?[0-9]+|[][{}():,])')


def parse_debug(text):
    tokens = []
    pos = 0
    while pos < len(text):
        match = TOKEN.match(text, pos)
        if not match:
            raise ValueError(f'Unexpected Rust debug text at {pos}')
        tokens.append(match[1])
        pos = match.end()
    i = 0

    def take(expected=None):
        nonlocal i
        if i >= len(tokens):
            raise ValueError('Truncated Rust debug value')
        token = tokens[i]
        if expected is not None and token != expected:
            raise ValueError(f'Expected {expected}, found {token}')
        i += 1
        return token

    def peek():
        return tokens[i] if i < len(tokens) else None

    def value():
        token = take()
        if re.fullmatch(r"-?[0-9]+", token):
            return int(token)
        if token in ('true', 'false', 'None'):
            return {'true': True, 'false': False, 'None': None}[token]
        if token == '(':
            values = [value()]
            while peek() == ',':
                take(',')
                values.append(value())
            take(')')
            return tuple(values)
        if token == '[':
            values = []
            while peek() != ']':
                values.append(value())
                if peek() != ']':
                    take(',')
            take(']')
            return values
        if not re.fullmatch('[A-Za-z_][A-Za-z_0-9]*', token):
            raise ValueError(f'Unexpected token {token}')
        if peek() == '(':
            take('(')
            values = [value()]
            while peek() == ',':
                take(',')
                values.append(value())
            take(')')
            if token == 'Some':
                if len(values) != 1:
                    raise ValueError('Some must have exactly one argument')
                return values[0]
            return {'type': token, 'value': values[0]} if len(values) == 1 else {'type': token, 'values': values}
        if peek() == '{':
            take('{')
            fields = {'type': token}
            while peek() != '}':
                key = take()
                if key in fields:
                    raise ValueError(f'Duplicate field {key}')
                take(':')
                fields[key] = value()
                if peek() != '}':
                    take(',')
            take('}')
            return fields
        return token

    result = value()
    if i != len(tokens):
        raise ValueError('Trailing Rust debug tokens')
    return result


def read_trace(text):
    lines = text.splitlines()
    version = lines.pop(0) if lines else None
    if version not in ('mtg-bench-debug-trace-v1', 'mtg-bench-debug-trace-v2'):
        raise ValueError('Unsupported Rust trace version')
    if not lines or lines.pop() != 'complete':
        raise ValueError('Rust trace is truncated, not a complete game')
    states, actions = [], []
    for i, line in enumerate(lines):
        parts = line.split('\t')
        if i % 2 == 0:
            if len(parts) != (3 if version.endswith('v2') else 2) or parts[0] != 'state':
                raise ValueError(f'Expected state at record {i}')
            state = parse_debug(parts[1])
            if state.get('type') != 'Game':
                raise ValueError('Expected production Game state')
            if version.endswith('v2'):
                effective = parse_debug(parts[2])
                if (not isinstance(effective, list) or
                        any(not isinstance(p, dict) or set(p) != {'type', 'id', 'power', 'toughness', 'flying'}
                            or p['type'] != 'Effective' or type(p['id']) is not int
                            or type(p['power']) is not int or type(p['toughness']) is not int
                            or type(p['flying']) is not bool for p in effective) or
                        len({p['id'] for p in effective}) != len(effective)):
                    raise ValueError('Malformed effective-characteristic observation')
                state['effective'] = effective
            states.append(state)
        else:
            if len(parts) != 3 or parts[0] != 'action' or parts[1] not in ('One', 'Two'):
                raise ValueError(f'Expected action at record {i}')
            actions.append({'actor': parts[1], 'action': parse_debug(parts[2])})
    if len(states) != len(actions) + 1 or states[-1]['outcome'] is None:
        raise ValueError('Missing terminal state')
    return states, actions
