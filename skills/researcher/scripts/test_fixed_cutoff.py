"""Use a private board. SQLite itself enforces the cut even for older clients."""
import sqlite3
import time
import unittest
from types import SimpleNamespace

import tickets


class FixedCutoff(unittest.TestCase):
    def test_finish_issued_only(self):
        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        db.row_factory = sqlite3.Row
        db.executescript(tickets.SCHEMA)
        now = int(time.time())

        def run(at, action, key, **kw):
            args = SimpleNamespace(owner="one", id=key, action=action, **kw)
            return tickets.run(db, args, at)

        start = run(now, "start-window", "pilot", hours=4, fixed_cutoff=True)
        self.assertEqual(start["closes_at"], tickets.utc(now + 14400))
        with self.assertRaisesRegex(sqlite3.IntegrityError, "fixed admission"):
            run(now, "extend-window", "pilot", until=tickets.utc(now + 21600))
        # Place the test board one second before its deadline, then cross it
        # deterministically by installing SQLite's clock function.
        cut = now + 14400
        db.create_function("strftime", 2, lambda fmt, source: str(cut - 1))
        fields = dict(question="test", family="pilot", test="decisive", verifies=None)
        run(cut - 1, "add", "last", seen=0, **fields)
        run(cut - 1, "claim", "last")
        db.create_function("strftime", 2, lambda fmt, source: str(cut))
        with self.assertRaisesRegex(sqlite3.IntegrityError, "ticket creation closed"):
            run(cut, "add", "late", seen=1, **fields)
        with self.assertRaisesRegex(ValueError, "finish"):
            run(cut, "start-window", "more", hours=4, fixed_cutoff=True)
        for i in range(7):
            run(cut + 1200*i, "checkpoint", "last", epoch=1, note="finishing")
        run(cut + 7300, "close", "last", epoch=1, note="verified")
        self.assertEqual(tickets.window(db, cut + 7300)["status"], "finished")
