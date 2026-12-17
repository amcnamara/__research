"""Focused windows use the ordinary scheduler and skip unrelated evaluation."""
from pathlib import Path
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

import audit
import audit_slot


class FocusSchedule(unittest.TestCase):
    def setUp(self):
        self.start = audit.seconds("2026-12-17T05:14:09Z")
        self.cut = self.start + 6 * 3600
        self.end = self.start + 8 * 3600
        self.schedule = dict(run_id="gap", thread_id="lead", researchers=["w","done"],
                             interval_seconds=900, name="test", instructions="test",
                             alignment_instructions="a", refill_instructions="r",
                             working_directory=".", focus_end=audit.utc_stamp(self.end),
                             cutoff_at=audit.utc_stamp(self.cut))
        self.window = dict(id="gap", status="accepting", outstanding=2,
                           opens_at=audit.utc_stamp(self.start), closes_at=audit.utc_stamp(self.cut),
                           focus_end=audit.utc_stamp(self.end), supervisor="lead")
        self.state = {}
        self.calls = []

    def dispatch(self, now):
        def enqueue(slot, phase):
            self.calls.append((slot, phase))
            prompt = audit.build_prompt(self.schedule, slot, phase)
            self.assertIn("NP vs RP", prompt)
            self.assertNotIn("rebuild and check", prompt)
            if phase == "finished":
                self.assertIn("publish-final", prompt)
            return "queued"
        with patch.object(audit, "save_state"):
            audit.tick(self.schedule, self.window, self.state, now, enqueue, lambda _: None)

    def test_eight_hours(self):
        for now in range(self.start, self.end + 900, 60):
            if now >= self.cut:
                self.window.update(status="draining")
            if now >= self.end:
                self.window.update(status="finished", outstanding=0,
                                   stop=dict(reason="deadline", at=audit.utc_stamp(self.end)))
            self.dispatch(now)
        self.assertEqual([p for _,p in self.calls],
                         ["accepting"]*24 + ["draining"]*8 + ["finished"])
        self.assertEqual(len(set(t for t,_ in self.calls)), 33)
        self.assertEqual(self.calls[-1][0], self.end + 51)

    def test_early_stop(self):
        self.dispatch(self.start)
        self.window.update(status="finished", outstanding=0, stop=dict(
            at=audit.utc_stamp(self.start+10), reason="exhausted", owners=["w"]))
        self.dispatch(self.start+10)
        self.assertEqual(self.calls, [])
        sent = []
        def send(who, message):
            self.assertIn("STOP", message)
            sent.append(who)
            return "receipt"
        with patch.object(audit, "save_state"):
            for _ in range(2):
                audit.stop_alerts(self.schedule,self.window,self.state,send)
        self.assertCountEqual(sent, ["lead","w"])
        self.dispatch(self.start+51)
        self.assertEqual(self.calls, [(self.start+51, "finished")])
        self.assertEqual(self.state["closes_at"], audit.utc_stamp(self.cut))
        self.schedule["thread_id"] = "someone else"
        with self.assertRaises(ValueError):
            self.dispatch(self.start+60)

    def test_no_evaluation_outside_scope(self):
        with tempfile.TemporaryDirectory() as directory:
            here = Path(directory) / ".tasks/research"
            here.mkdir(parents=True)
            with sqlite3.connect(here / "tickets.sqlite3") as db:
                db.executescript("CREATE TABLE research_windows(id,opened_at);"
                                 "CREATE TABLE focus_limits(id,ends_at);")
                db.execute("INSERT INTO research_windows VALUES('gap',?)",(self.start,))
                db.execute("INSERT INTO focus_limits VALUES('gap',?)",(self.end,))
            db.close()
            with patch.object(audit_slot, "git", return_value=b"worktree "+directory.encode()+bytes(1)):
                for when, expected in [(self.start-1,False),(self.start,True),
                                       (self.end+51,True),(self.end+900,False)]:
                    self.assertEqual(audit_slot.focused(".",audit.utc_stamp(when)),expected)
