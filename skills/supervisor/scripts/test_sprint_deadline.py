"""Exercise a finite supervisor schedule without any real dispatches or board writes."""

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


if __name__ == "__main__":
    unittest.main()
