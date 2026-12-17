"""All clocks, tickets and notifications here are local to a private test."""
import sqlite3
import sys
import time
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import during
import tickets


class Focus(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.row_factory = sqlite3.Row
        self.db.executescript(tickets.SCHEMA)
        self.now = int(time.time())
        self.start = self.step("start-window", fixed_cutoff=True, hours=6, focus_hours=8)
        self.fields = dict(family="family", test="test", question="question", verifies=None)
        self.step("add", seen=0, **self.fields)
        self.step("add", seen=1, id="spare", **self.fields)
        self.step("claim", owner="researcher")
        self.step("checkpoint", epoch=1, note="last evidence", owner="researcher")

    def step(self, action, owner="lead", id="run", after=0, **fields):
        return tickets.run(self.db, SimpleNamespace(owner=owner, action=action, id=id, **fields),
                           self.now + after)

    def test_route_stop(self):
        self.assertTrue(during.active(self.db, "run"))
        with self.assertRaisesRegex(ValueError, "supervisor"):
            self.step("add", owner="researcher", seen=2, id="extra", **self.fields)
        for who, why, run in [("researcher","exhausted","run"), ("lead","equal","old"),
                              ("other","unequal","run")]:
            with self.assertRaises(ValueError):
                self.step("halt", owner=who, id=run, reason=why, evidence="example")
        stop = self.step("halt", after=77, reason="exhausted", evidence="adverse calculation")
        self.assertEqual(stop["outstanding"], 0)
        self.assertEqual(stop["closes_at"], self.start["closes_at"])
        self.assertEqual(stop["stop"]["at"], tickets.utc(self.now+77))
        self.assertEqual(stop, self.step("halt", reason="equal", evidence="second notice"))
        self.assertFalse(during.active(self.db, "run"))
        self.assertEqual(during.execute(self.db, "run", ["never-started"]), 125)
        for key in ("run", "spare"):
            self.assertEqual(self.step("show", id=key)["state"], "parked")
        self.assertEqual(self.step("show")["handoff"], "last evidence")
        with self.assertRaisesRegex(ValueError, "STOP"):
            self.step("checkpoint", owner="researcher", epoch=1, note="late")
        with self.assertRaisesRegex(sqlite3.IntegrityError, "sprint stopped"):
            self.db.execute("INSERT INTO tickets(id,question,family,test) VALUES('late','q','f','t')")
        self.step("start-window", id="next", hours=6, fixed_cutoff=True)
        with self.assertRaisesRegex(ValueError, "parked"):
            self.step("claim", owner="researcher")

    def test_proof(self):
        stopped = self.step("halt", owner="researcher", reason="unequal", evidence="proof")
        self.assertEqual(stopped["stop"]["reporter"], "researcher")

    def test_hard_clock(self):
        self.assertEqual(self.step("window", after=21599)["status"], "accepting")
        self.assertEqual(self.step("window", after=21600)["status"], "draining")
        self.assertEqual(self.step("window", after=28799)["status"], "draining")
        self.assertEqual(self.step("window", after=28800)["stop"]["reason"], "deadline")
        self.assertEqual(self.step("window", after=30000)["outstanding"], 0)

    def test_computation(self):
        self.assertEqual(during.execute(self.db, "run", [sys.executable, "-c", "exit(7)"]), 7)
        with patch.object(during, "active", side_effect=[True, False]):
            self.assertEqual(during.execute(self.db, "run",
                                           [sys.executable, "-c", "import time; time.sleep(60)"]), 125)
