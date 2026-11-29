"""Independently enumerate actual compiler wires and rebuild the original clause bounds."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

from check_lean_intact_gate_partition import INTACT
from check_lean_positive_syndrome_partition import POSITIVE
from check_lean_robust_decoder import MODULES
from check_large_signed_classes_on_ordinary_gap_and_row_inputs import native_counts
from native_reprint_of_robust_matching_losses import raw_parity_rows
from positive_wire_contraction_for_the_robust_row_mean import clause_flags
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, clause_gate_blocks


def literal_check():
    signs = [tuple(i*s for i, s in enumerate(pattern, 1))
             for pattern in product((-1, 1), repeat=3)]
    formulas = [[row] for row in signs]
    formulas += [[signs[0], signs[-1], (-1, 2, -4)], signs]
    shapes = set()
    checked = assignments = 0
    optima = set()
    for rows in formulas:
        blocks = list(clause_gate_blocks(rows))
        old = sorted({abs(v) for row in rows for v in row})
        low = len(rows)
        for bits in product((0, 1), repeat=len(old)):
            x = dict(zip(old, bits))
            base = sum(not any(x[abs(v)] ^ (v < 0) for v in row) for row in rows)
            low = min(low, base)
            combined = Counter({0: 1})
            for row, gates in zip(rows, blocks, strict=True):
                private = sorted({s for gate in gates for s in gate[:3]}-{0}-set(old))
                hist = Counter()
                for values in product((0, 1), repeat=len(private)):
                    w = {0: 0} | x | dict(zip(private, values))
                    e = sum((w[a] & w[b]) ^ inv ^ w[c] for a, b, c, inv in gates)
                    hist[e] += 1
                    assignments += 1
                expected = clause_flags(row, x)
                assert [hist[i] for i in range(len(gates)+1)] == expected
                shapes.add((len(gates), tuple(expected)))
                next_hist = Counter()
                for a, n in combined.items():
                    for b, m in hist.items():
                        next_hist[a+b] += n*m
                combined = next_hist
            assert min(combined) == base
            for q in (F(1, 2**502), F(3, 2**505)):
                z = sum(count*q**j for j, count in combined.items())
                tilt = sum(count*(4*q)**j for j, count in combined.items())
                perturb = 1+F(1, 2**480)
                assert q**base <= z <= 5**base*perturb**len(rows)*q**base
                assert tilt <= 4**base*perturb**len(rows)*z
                checked += 1
        optima.add(low)
    assert optima == {0, 1} and len(shapes) == 26
    return assignments, len(shapes), checked


def named_wire_check():
    """Count all centered wire assignments simultaneously, using one bit per assignment."""
    corners = [tuple(i*s for i, s in enumerate(signs, 1))
               for signs in product((-1, 1), repeat=3)]
    fixtures = [[(-31, 7, -19)], [(-7, 19, -31), (31, -7, 19), (-11, -19, 7)], corners]
    totals = []
    for rows in fixtures:
        gates = [gate for block in clause_gate_blocks(rows) for gate in block]
        names = list(dict.fromkeys(s for gate in gates for s in gate[:3] if s))
        assignments = 1 << len(names)
        mask = (1 << assignments)-1
        values = {0: 0}
        for index, name in enumerate(names):
            if index < 3:
                tile = bytes([(0xaa, 0xcc, 0xf0)[index]])
            else:
                length = 1 << (index-3)
                tile = bytes(length)+b"\xff"*length
            values[name] = int.from_bytes(tile*(assignments//(8*len(tile))), "little")
        planes = [0]*len(gates).bit_length()
        for left, right, out, inverse in gates:
            carry = (values[left] & values[right]) ^ values[out] ^ (mask if inverse else 0)
            for j, bit in enumerate(planes):
                planes[j], carry = bit ^ carry, bit & carry
            assert carry == 0
        bins = [mask]
        for bit in planes:
            bins = [cell & (mask ^ bit) for cell in bins]+[cell & bit for cell in bins]
        actual = Counter({j: cell.bit_count() for j, cell in enumerate(bins) if cell})
        old = sorted({abs(s) for row in rows for s in row})
        expected = Counter()
        for bits in product((0, 1), repeat=len(old)):
            word = dict(zip(old, bits))
            counts = Counter({0: 1})
            for row in rows:
                updated = Counter()
                for e, ways in enumerate(clause_flags(row, word)):
                    for g, previous in counts.items():
                        updated[g+e] += ways*previous
                counts = updated
            expected.update(counts)
        assert expected == actual and sum(actual.values()) == assignments
        g, s = native_counts(rows)
        lift = RobustMatchingLift(rows, 13)
        assert sum(1 for _ in raw_parity_rows(lift)) == s and g == len(gates)
        assert 4*sum(rhs != 0 for _, rhs in lift.base) == 16*g
        v = min(actual)
        assert 4240*g <= s and 2*len(rows)+3*v <= g
        assert F(3*len(rows)+4*v, 1491*s)+F(1, 2**126) < F(1, 2**22)
        totals.append((assignments, v, s))
    assert [loss for _, loss, _ in totals] == [0, 0, 1]
    return totals


def lean_build(executable):
    root = Path(__file__).resolve().parents[1]/"lean"
    version = subprocess.check_output([executable, "--version"], cwd=root, text=True)
    if "4.19.0" not in version or "6caaee842e94" not in version:
        raise ValueError("expected the pinned Lean 4.19.0 compiler")
    new = ("DyadicThermalMean", "FiniteRootOverhead", "RobustThermalSecant", "FiniteIntegerPowerMean",
           "RobustOldThermalTables", "RobustOldSubcube", "OldLossMomentTransfer",
           "RobustLiteralClauseTilt", "RobustOldWordTilt", "RobustMinimizingOldMoment",
           "FiniteNamedBitSums", "RobustClauseRoster", "RobustCenteredOldSum",
           "RobustNumberedMinimumInterval")
    names = ("native_clause_odds", "cold_clause_bounds", "warm_clause_bound", "old_word_bounds",
             "factored_minimum_bound", "reorder_named", "named_product", "complete_roster",
             "centered_factored", "centered_minimum_bound", "numbered_mean_of_original_minimum",
             "numbered_interval_sizes", "numbered_minimum_interval")
    with tempfile.TemporaryDirectory() as out:
        env = dict(os.environ, LEAN_PATH=out)
        cmd = [executable, "-t", "0", "-s", "131072", "--root=."]
        for module in (*MODULES, *POSITIVE, *INTACT, *new):
            subprocess.run([*cmd, "-o", str(Path(out)/(module+".olean")), module+".lean"],
                           cwd=root, env=env, check=True)
        names = tuple("RobustLift.Positive."+s for s in names)
        src = "import RobustNumberedMinimumInterval\n"+"".join(f"#print axioms {s}\n" for s in names)
        report = subprocess.check_output([*cmd, "--stdin"], input=src, cwd=root, env=env, text=True)
        for name in names:
            assert any(line in report.splitlines() for line in (
                f"'{name}' does not depend on any axioms",
                f"'{name}' depends on axioms: [propext, Quot.sound]"))
        print(report.rstrip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    lean_build(args.lean)
    print("Named private assignments, profile shapes, fixed-old-word moment comparisons:", literal_check())
    print("Complete centered wire cubes (assignments, minimum gate loss, parity rows):", named_wire_check())
