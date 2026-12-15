import sqlite3
import unittest

from research_capacity import summarize


class WindowTest(unittest.TestCase):
    def test_ownership_and_cutoff(self):
        # Close clears tickets.owner. Only events can reconstruct attribution.
        with sqlite3.connect(":memory:") as db:
            db.executescript("""
              CREATE TABLE research_windows(id,opened_at,closes_at);
              CREATE TABLE tickets(id,verifies);
              CREATE TABLE events(seq INTEGER PRIMARY KEY,ticket,at,action,owner,note);
              INSERT INTO research_windows VALUES ('run',0,20000);
              INSERT INTO tickets VALUES ('a',NULL),('b','a'),('c','a'),('d','a'),
                                            ('e',NULL),('f',NULL),('g',NULL);
            """)
            events = [
                ("a", 0, "add", None, ""),
                ("a", 1, "claim", "a1", ""),
                ("a", 200, "checkpoint", "a1", ""),
                ("a", 10801, "close", "a1", "done"),
                ("b", 10801, "add", None, ""),
                ("b", 10807, "claim", "a1", ""),
                ("b", 10900, "close", "a1", "done"),
                ("c", 10900, "add", None, ""),
                ("c", 10900, "claim", "lead", ""),
                ("c", 10930, "close", "lead", "done"),
                ("d", 10940, "add", None, ""),
                ("d", 10950, "claim", "admin", ""),
                ("d", 10952, "close", "admin", "Administrative correction. duplicate"),
                ("e", 10953, "add", None, ""),
                ("e", 10954, "claim", "a1", ""),
                ("e", 19999, "claim", "a2", ""),
                ("e", 20100, "close", "a2", "done"),
                ("f", 19999, "add", None, ""),
                ("g", 20000, "add", None, ""),
            ]
            db.executemany(
                "INSERT INTO events(ticket,at,action,owner,note) VALUES (?,?,?,?,?)",
                events,
            )
            data = summarize(db, "run", "lead")
            self.assertEqual(data["admitted"], 6)
            self.assertEqual(data["outstanding"], 1)
            self.assertEqual(data["research closed by these owners"], 3)
            self.assertEqual(data["closing owners"], 2)
            self.assertEqual(data["linked checks"], 1)
            self.assertEqual(data["at least three hours claim to close"], 1)
            self.assertEqual(data["single-claim closed tickets"], 2)
            self.assertEqual(
                data["median gap between single-claim tickets in seconds"], 6
            )
            self.assertEqual(
                data["last return past cutoff seconds including coordinator"], 100
            )
            with self.assertRaises(ValueError):
                summarize(db, "run", "bad-owner")
            with self.assertRaises(ValueError):
                summarize(db, "absent")
