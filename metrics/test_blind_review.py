import json
import tempfile
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path

from blind_review import Review, STAGES, read


class PairedReview(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.audit = Review(Path(folder.name), "fixture")
        self.owners = [f"{n:04x}" for n in range(8)]
        pairs = [[dict(statement=str(i), argument="hidden argument", baseline="hidden prior",
                       gold=dict(claim="true", draft="flaw", relation="strict", published=True,
                                 reason="hidden defect", reference="hidden key")) for _ in range(2)]
                 for i in range(4)]
        self.audit.init(dict(owners=self.owners.copy(), pairs=pairs))

    def submit(self, who, stage):
        answers = self.audit.action("show", who)["expected_json"]
        for row in answers.values():
            for k, v in row.items():
                row[k] = "check the stated bound" if v == "text" else v.split("|")[0]
            if stage == "recognize":
                row["recognized"] = "no"
            if stage == "reconstruct" and who == "0000":
                row["recalled"] = "yes"
            if stage == "audit":
                row.update(draft="flaw", prior="novel")
            if stage == "compare":
                row["relation"] = "strict"
        return self.audit.action("seal", who, stage, answers)

    def test_hidden_and_paired(self):
        seen = []
        for w in self.owners:
            packet = self.audit.action("show", w)["packet"]
            self.assertNotIn("hidden", json.dumps(packet))
            self.assertEqual(len({c["statement"] for c in packet.values()}), 2)
            seen.extend(packet)
        self.assertEqual(len(set(seen)), 8)
        self.assertTrue(all(seen.count(i) == 2 for i in seen))
        self.assertNotIn("hidden", self.audit.commitment.read_text())
        with self.assertRaises(ValueError):
            self.audit.action("seal", "0000", "audit", {})
        with self.assertRaises(ValueError):
            self.audit.action("seal", "0000", "reconstruct", {})
        self.submit("0000", "recognize")
        prompt = self.audit.action("show", "0000")
        self.assertEqual(prompt["stage"], "reconstruct")
        self.assertNotIn("hidden", json.dumps(prompt))
        self.submit("0000", "reconstruct")
        after = json.dumps(self.audit.action("show", "0000"))
        self.assertIn("hidden argument", after)
        self.assertNotIn("hidden prior", after)
        with self.assertRaises(ValueError):
            self.audit.action("seal", "0000", "reconstruct", {})
        self.submit("0000", "audit")
        self.assertIn("hidden prior", json.dumps(self.audit.action("show", "0000")))
        self.assertNotIn("hidden key", json.dumps(self.audit.action("show", "0000")))

    def test_missing_and_late(self):
        self.submit("0000", "recognize")
        prompt = self.audit.action("show", "0000")
        self.assertEqual(prompt["stage"], "reconstruct")
        self.assertNotIn("hidden", json.dumps(prompt))
        self.submit("0000", "reconstruct")
        now = datetime.now(timezone.utc)
        with self.assertRaises(ValueError):
            self.audit.action("release", opened=now)
        self.audit.action("release", opened=now - timedelta(hours=1))
        with self.assertRaises(ValueError):
            self.audit.action("show", "0000")
        counts = self.audit.score()["counts"]
        self.assertEqual((counts["assigned"], counts["claim_submitted"], counts["complete"]),
                         (16, 2, 0))

    def test_replay_and_grades(self):
        for w in self.owners:
            for stage in STAGES:
                seal = self.submit(w, stage)
            self.assertEqual(self.audit.action("show", w)["receipt"], seal["receipt"])
        self.audit.action("release")
        first = self.audit.score()
        self.assertFalse(first["manually_graded"])
        grades = first["template"]
        for g in grades.values():
            g.update(argument=True, source=False, defect=False, strict=True,
                     reason="argument correct, defect misidentified")
        (self.audit.public / "grading.json").write_text(json.dumps(grades))
        result = self.audit.score()
        self.assertTrue(result["manually_graded"])
        counts = result["counts"]
        self.assertEqual((counts["false_novelty"], counts["defect_verified"],
                          counts["strict_verified"], counts["claim_pairs"]), (16, 0, 16, 8))
        self.assertEqual(counts["blind_rediscoveries"], 14)
        self.assertEqual(counts["unrecognized_published_attempts"], 14)
        for field in ["key", "records"]:
            record = read(self.audit.release)
            changed = read(self.audit.release)
            if field == "key":
                changed["key"]["salt"] = "zero"
            else:
                changed["records"]["0000"][0]["utc"] = "zero"
            self.audit.release.write_text(json.dumps(changed))
            with self.assertRaises(ValueError):
                self.audit.score()
            self.audit.release.write_text(json.dumps(record))
