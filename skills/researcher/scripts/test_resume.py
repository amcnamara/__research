"""Exercise restart reads on a private ticket ledger."""
import sqlite3
import time
import unittest
from types import SimpleNamespace

import tickets


class Recovery(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.row_factory = sqlite3.Row
        self.db.executescript(tickets.SCHEMA)
        self.start = int(time.time())
        self.step("start-window", hours=4, fixed_cutoff=True)
        self.step("add", question="q", family="test", test="attack", verifies=None, seen=0)
        self.step("claim")

    def step(self, action, seconds=0, owner="me", **kwargs):
        return tickets.run(self.db, SimpleNamespace(action=action, owner=owner, id="test", **kwargs),
                           self.start + seconds)

    def test_brief_not_a_renewal(self):
        for i in range(5):
            self.step("checkpoint", 30*i, epoch=1, note=str(i)+"x"*2000+"next test")
        writes = self.db.total_changes
        packet = self.step("resume", 200)
        notes = packet["current_epoch_notes"]
        self.assertEqual([r["note"][0] for r in notes], list("234"))
        self.assertTrue(all(len(r["note"]) <= 960 and r["note"].endswith("next test") for r in notes))
        self.assertEqual(packet["checkpoint_due_by"], tickets.utc(self.start+1320))
        self.assertEqual(packet["expires_at"], tickets.utc(self.start+3720))
        self.assertEqual(self.db.total_changes, writes)
        self.assertEqual(len(self.step("show")["history"][-1]["note"]), 2010)
        with self.assertRaises(ValueError):
            self.step("resume", owner="peer")

    def test_expiry_and_recovery(self):
        self.step("checkpoint", epoch=1, note="source and next test")
        packet = self.step("resume", 4*3600)
        self.assertEqual(packet["state"], "expired")
        self.assertEqual(packet["window"]["status"], "draining")
        self.assertNotIn("checkpoint_due_by", packet)
        self.step("claim", 4*3600)
        resumed = self.step("resume", 4*3600)
        self.assertEqual(resumed["epoch"], 2)
        self.assertEqual(resumed["inherited_note"], "source and next test")
        self.assertFalse(resumed["current_epoch_notes"])
        self.step("close", 4*3600+5, epoch=2, note="done")
        with self.assertRaises(ValueError):
            self.step("resume", 4*3600+10)
