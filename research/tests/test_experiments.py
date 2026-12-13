import contextlib
import copy
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from mtg_data import experiments as e, snapshots as s
from mtg_data.__main__ import main

FIXTURE = Path(__file__).parent / "fixtures/catalog.jsonl"


class Experiments(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.directory = Path(e.fixture_catalog(FIXTURE, self.root)["directory"])

    def test_walkthrough_and_queries_offline(self):
        with patch("urllib.request.urlopen", side_effect=AssertionError("network forbidden")):
            walk = e.walkthrough(self.directory)
            self.assertEqual(walk["features"]["count"], 6)
            self.assertEqual(len(walk["multiface"]["rows"]), 2)
            self.assertEqual(walk["comparison"]["rows"], [])
            cohort = e.query(self.directory, "standard")["rows"]
            self.assertEqual(len(cohort), 4)  # two printings count once
            self.assertNotIn("o-variable", {r["oracle_id"] for r in cohort})
            dist = walk["distributions"]["rows"]
            for field in ("cmc", "colors", "color_identity", "type_line"):
                self.assertEqual(sum(r["cards"] for r in dist[field]), 4)
            card = e.query(self.directory, "card", "o-normal")["rows"]
            self.assertEqual(card["cards"][0]["power"], "2")
            self.assertEqual(card["faces"][0]["face_index"], 0)

    def test_features_presence_symbols_and_no_art_or_prices(self):
        artifact = e.features(self.directory)
        self.assertEqual(artifact, e.features(self.directory))
        cards = {r["oracle_id"]: r for r in artifact["cards"]}
        var = cards["o-variable"]["structured"]
        self.assertEqual(var["values"]["power"], "*")
        self.assertTrue(var["symbolic"]["power"])
        self.assertTrue(var["numeric_missing"]["power"])
        self.assertFalse(var["missing"]["power"])
        self.assertEqual(var["mana_symbols"], ["X", "W/U", "B/P"])
        normal = cards["o-normal"]
        self.assertEqual(normal["structured"]["numeric"]["power"], 2)
        self.assertFalse(normal["structured"]["missing"]["colors"])
        self.assertIn('power: "2"', normal["text"])
        self.assertIn('oracle_text: ""', normal["text"])
        self.assertTrue(cards["o-absent"]["structured"]["absent"]["mana_cost"])
        structured = e.structured({"power": None, "colors": []}, e.c.GAME_FIELDS)
        self.assertFalse(structured["absent"]["power"])
        self.assertTrue(structured["missing"]["power"])
        for forbidden in ("prices", "edhrec", "image_uris", "card_back_id", "never-fetch", "illustration", "released_at"):
            self.assertNotIn(forbidden, json.dumps(artifact))

    def test_template_invalidation_and_name_ablation(self):
        game = {"name": "Bear", "mana_cost": "{1}{G}", "type_line": "Creature — Bear", "colors": ["G"], "power": "2", "toughness": "2", "oracle_text": "Bear attacks."}
        a = e.representation(game)
        self.assertEqual(a, e.representation(game))
        no_name = e.representation(game, True)
        self.assertNotIn('name:', no_name["text"])
        self.assertIn('<name> attacks.', no_name["text"])
        self.assertNotEqual(a["input_hash"], no_name["input_hash"])
        for field in ("mana_cost", "type_line", "colors", "power", "toughness", "oracle_text"):
            changed = copy.deepcopy(game)
            changed[field] = ["U"] if field == "colors" else "changed"
            self.assertNotEqual(a["input_hash"], e.representation(changed)["input_hash"])
        with patch.dict(e.TEMPLATE, {"version": "full-card-v2"}):
            self.assertNotEqual(a["input_hash"], e.representation(game)["input_hash"])
        multi = {"card_faces": [{"name": "A", "power": "2"}, {"name": "B", "power": "3"}]}
        text = e.representation(multi)
        multi["card_faces"].reverse()
        self.assertNotEqual(text["input_hash"], e.representation(multi)["input_hash"])
        self.assertLess(text["text"].index('name: "A"'), text["text"].index('name: "B"'))

    def test_split_reproducibility_and_identity_no_leakage(self):
        split = e.splits(self.directory, 42, .5)
        self.assertEqual(split, e.splits(self.directory, 42, .5))
        self.assertNotEqual(split["manifest_hash"], e.splits(self.directory, 43, .5)["manifest_hash"])
        assignment = split["assignments"]
        train = {k for k, v in assignment.items() if v == "train"}
        test = {k for k, v in assignment.items() if v == "test"}
        self.assertTrue(train and test)
        self.assertFalse(train & test)
        self.assertEqual(len(split["printings"]), 7)
        for row in split["printings"] + split["faces"]:
            self.assertIn(row["oracle_id"], train | test)
        normal = [r for r in split["printings"] if r["oracle_id"] == "o-normal"]
        self.assertEqual(len(normal), 2)
        for value in (0, 1, -1, float("nan"), float("inf")):
            with self.assertRaises(s.SnapshotError):
                e.splits(self.directory, 42, value)

    def test_revision_diff_dataset_hash_and_grouped_revisions(self):
        records = [json.loads(line) for line in FIXTURE.read_text().splitlines()]
        records[1]["power"] = "3"  # reprint with a different observed revision
        records = [r for r in records if r["oracle_id"] != "o-absent"]
        added = copy.deepcopy(records[0]); added.update(id="new", oracle_id="o-new")
        records.append(added)
        path = self.root / "changed.jsonl"
        path.write_text("\n".join(json.dumps(r) for r in records))
        other = Path(e.fixture_catalog(path, self.root / "other")["directory"])
        changes = e.query(self.directory, "compare", other=other)
        self.assertEqual({r["oracle_id"]: r["change"] for r in changes["rows"]},
                         {"o-normal": "changed", "o-absent": "removed", "o-new": "added"})
        split = e.splits(other, 42)
        normal = [r for r in split["printings"] if r["oracle_id"] == "o-normal"]
        self.assertEqual(len({r["card_version"] for r in normal}), 2)
        self.assertEqual(split["assignments"]["o-normal"], e.splits(self.directory, 42)["assignments"]["o-normal"])
        self.assertNotEqual(split["dataset_hash"], e.splits(self.directory, 42)["dataset_hash"])

    def test_cli_examples_and_actionable_errors(self):
        for args in (["query", str(self.directory), "card", "--card", "o-normal"],
                     ["query", str(self.directory), "faces", "--card", "o-modal"],
                     ["query", str(self.directory), "standard"],
                     ["query", str(self.directory), "distributions"],
                     ["query", str(self.directory), "compare", "--other", str(self.directory)],
                     ["walkthrough", str(self.directory)],
                     ["features", str(self.directory), "--exclude-name"],
                     ["split", str(self.directory), "--seed", "42"]):
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(main(args), 0)
                self.assertIsInstance(json.loads(out.getvalue()), dict)
        for args, message in ((["query", str(self.directory), "card"], "--card"),
                              (["query", str(self.directory), "card", "--card", "missing"], "No card"),
                              (["query", str(self.directory), "compare"], "--other"),
                              (["split", str(self.directory), "--seed", "42", "--test-fraction", "nan"], "--test-fraction")):
            with contextlib.redirect_stderr(io.StringIO()) as err:
                self.assertEqual(main(args), 1)
                self.assertIn(message, err.getvalue())


if __name__ == "__main__":
    unittest.main()
