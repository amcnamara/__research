import unittest

from proof_obligations import changes, parse, report

PROOF = "https://github.com/amcnamara/__research/blob/" + "a" * 40 + "/proof.md"
REVIEW = PROOF.replace("a" * 40, "b" * 40)
TEXT = f"""
## Routes
| Route | Scope | Conclusion | All required |
|---|---|---|---|
| random | primary | deterministic | READ, LIFT, REMOVE |
| special | conditional | deterministic with premise | READ, LIFT, PBQP |

## Claims
| ID | Exact burden | Status | Lean | Evidence |
|---|---|---|---|---|
| READ | reader for all inputs | open | none | — |
| LIFT | given the reader | argued | none | [r]({PROOF}) |
| REMOVE | eliminate randomness | open | none | — |
| PBQP | class premise | external | none | — |
| FINITE | small alphabet shortcut | refuted | none | [r]({PROOF}) |
"""


class RegisterTest(unittest.TestCase):
    def test_one_transition_shared_by_two_routes(self):
        prior = parse(TEXT)
        new = TEXT.replace("argued", "reviewed").replace(
            f"[r]({PROOF})", f"[r]({PROOF}) [review]({REVIEW})", 1
        )
        updated = parse(new)
        delta = list(changes(prior, updated))
        self.assertEqual(len(delta), 1)
        self.assertIn("random, special", delta[0])
        self.assertEqual(list(changes(prior, prior)), [])
        output = list(report(*updated))
        self.assertIn("READ [open]", output[0])
        self.assertIn("REMOVE [open]", output[0])
        self.assertIn("PBQP [external]", output[1])
        self.assertIn("outside routes", output[2])
        self.assertIn("reviewed → argued", next(changes(updated, prior)))

    def test_no_silent_substitutions(self):
        for old, new in [
            ("all inputs", "affine inputs"),
            ("READ, LIFT, REMOVE", "READ, LIFT"),
            ("READ, LIFT, REMOVE", "READ, MISSING"),
            ("conditional", "primary"),
            ("argued", "reviewed"),
            ("argued | none", "argued | full"),
            ("FINITE |", "LIFT |"),
            ("refuted", "incorrect"),
            ("READ, LIFT, PBQP", "READ, LIFT"),
            (PROOF, "proof.md"),
        ]:
            with self.subTest(replacement=new), self.assertRaises(ValueError):
                list(changes(parse(TEXT), parse(TEXT.replace(old, new))))
