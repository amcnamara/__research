"""Exercise a finite supervisor schedule without any real dispatches or board writes."""

import json
import unittest
from unittest.mock import Mock, patch

import audit


class SprintDeadline(unittest.TestCase):
    def setUp(self):
        self.start = audit.seconds("2026-12-15T21:21:00Z")
        self.cut = self.start + 2 * 3600
        self.end = self.cut + 3600
        self.schedule = {
            "run_id": "test",
            "interval_seconds": 900,
            "ends_at": audit.utc_stamp(self.end),
            "name": "test",
            "instructions": "review",
            "alignment_instructions": "align",
            "refill_instructions": "reserve",
            "working_directory": ".",
        }
        self.board = {
            "id": "test",
            "opens_at": audit.utc_stamp(self.start),
            "closes_at": audit.utc_stamp(self.cut),
            "status": "accepting",
            "outstanding": 8,
        }

    @patch.object(audit, "save_state")
    def test_two_hour_admissions_one_hour_finish(self, _save):
        state, calls = {}, []

        def dispatch(slot, phase):
            calls.append((slot, phase))
            self.assertIn(
                self.schedule["ends_at"], audit.build_prompt(self.schedule, slot, phase)
            )
            return "queued"

        for now in range(self.start, self.end + 1, 60):
            if now >= self.cut:
                self.board.update(status="draining")
            if now >= self.end - 1500:
                self.board.update(status="finished", outstanding=0)
            ended = audit.tick(
                self.schedule,
                self.board,
                state,
                now,
                dispatch,
                lambda _: {"expires": self.end + 1},
            )
            self.assertEqual(ended, now >= self.end)
        self.assertEqual(
            [p for _, p in calls], ["accepting"] * 8 + ["draining"] * 2 + ["finished"]
        )
        self.assertEqual(len({slot for slot, _ in calls}), len(calls))
        self.assertNotIn("completed", state)  # Expiry cannot certify a report.

    @patch.object(audit, "save_state")
    def test_overrun_and_late_replay(self, _save):
        self.board.update(status="draining")
        deliver = Mock()
        self.assertTrue(
            audit.tick(self.schedule, self.board, {}, self.end, deliver, lambda _: None)
        )
        deliver.assert_not_called()
        clock = patch.object(audit.time, "time", return_value=self.end)
        with clock, self.assertRaisesRegex(RuntimeError, "deadline"):
            audit.queue_run(self.schedule, self.start, "draining")
        self.schedule["ends_at"] = self.board["closes_at"]
        with self.assertRaises(ValueError):
            audit.tick(
                self.schedule, self.board, {}, self.start, deliver, lambda _: None
            )

    @patch.object(audit, "save_state")
    def test_four_hour_cut_and_handoff_beyond_six(self, _save):
        state, calls = {}, []
        cut, target = self.start + 14400, self.start + 21600
        self.schedule.pop("ends_at")
        self.schedule.update(cutoff_at=audit.utc_stamp(cut), target_at=audit.utc_stamp(target))
        self.board["closes_at"] = self.schedule["cutoff_at"]

        def dispatch(slot, phase):
            calls.append((slot, phase))
            prompt = audit.build_prompt(self.schedule, slot, phase)
            self.assertIn(self.schedule["target_at"], prompt)
            self.assertNotIn("Skip prompts delivered after", prompt)
            return "queued"

        for now in range(self.start, target + 901, 60):
            if now >= cut:
                self.board.update(status="draining")
            self.assertFalse(audit.tick(self.schedule, self.board, state, now, dispatch, lambda _: None))
        self.assertEqual([phase for _, phase in calls], ["accepting"]*16 + ["draining"]*9)
        self.assertGreater(calls[-1][0], target)
        self.board.update(status="finished", outstanding=0)
        self.assertFalse(audit.tick(self.schedule, self.board, state, target+1800, dispatch, lambda _: None))
        self.assertEqual(calls[-1][1], "finished")
        receipt = {"type": audit.REPORT_TYPE, "run_id": "test", "report_sha": "1"*40,
                   "remote_sha": "1"*40, "slot": state["final_slot"]}
        self.assertTrue(audit.tick(self.schedule, self.board, state, target+1810, dispatch,
                                   lambda _: {"receipt": json.dumps(receipt)}))
        self.assertEqual(state["completed"], receipt)
        self.assertEqual(len(calls), 26)
        self.board["closes_at"] = audit.utc_stamp(cut + 1)
        with self.assertRaisesRegex(ValueError, "original cutoff"):
            audit.tick(self.schedule, self.board, {}, now, dispatch, lambda _: None)


if __name__ == "__main__":
    unittest.main()
