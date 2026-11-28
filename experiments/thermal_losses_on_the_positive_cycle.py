"""Literal repair, local thermal planting and transfer controls on the positive cycle."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random

from interior_selector_marginal import A, W, bridge, mul, power, private, trace_chain


def mask(row, first, gate):
    """False rows among the four active guard clauses and the trailing clause."""
    bits = tuple(row)
    status = 0
    for k, (host, negated) in enumerate(product(range(2), repeat=2)):
        if (1, 1-bits[first], gate) == (host, negated, 1 - (host & negated)):
            status |= 1 << k
    if gate and not any(bit for i, bit in enumerate(bits) if i != first):
        status |= 16
    return status


TABLE = {(row, first, gate): mask(row, first, gate)
         for row, first, gate in product(product(range(2), repeat=3), range(3), range(2))}


def clause_masks(raw, firsts, gates):
    return [TABLE[raw[j:j+3], first, gate] for j, (first, gate) in enumerate(zip(firsts, gates))]


def repair_controls():
    comparisons = 0
    for firsts in product(range(3), repeat=3):
        preimages = Counter()
        for raw in product(range(2), repeat=5):
            if raw[2]:
                continue
            false = sum((not any(raw[j:j+3])) << j for j in range(3))
            if not false:
                continue
            new_raw = (*raw[:2], 1, *raw[3:])
            new_gates = tuple(1-new_raw[j+f] for j, f in enumerate(firsts))
            assert not any(clause_masks(new_raw, firsts, new_gates))
            for gates in product(range(2), repeat=3):
                removed = sum(v.bit_count() for v in clause_masks(raw, firsts, gates))
                subset = false
                while subset:
                    assert subset.bit_count() <= removed <= 6
                    preimages[subset, new_raw, new_gates] += 1
                    comparisons += 1
                    subset = (subset-1) & false
        assert max(preimages.values()) == 8
    return comparisons


def planting_controls():
    exteriors = list(product(range(2), repeat=4))
    planted = (1, 0, 0, 0, 1)
    boundary_cases = alternatives = 0
    for exterior in exteriors:
        new_raw = exterior[:2] + planted + exterior[2:]
        for firsts in product(range(3), repeat=7):
            gates = tuple(1-new_raw[j+f] for j, f in enumerate(firsts))
            after = clause_masks(new_raw, firsts, gates)
            assert sum(v.bit_count() for v in after) == 1 and after[3] == 16
            boundary_cases += 1
    patterns = ((0,)*7, (1,)*7, (2,)*7, (0, 1, 2, 1, 2, 0, 1))
    for exterior in exteriors[::5]:
        new_raw = exterior[:2] + planted + exterior[2:]
        for firsts in patterns:
            planted_gates = tuple(1-new_raw[j+f] for j, f in enumerate(firsts))
            planted_status = sum(v << (5*j) for j, v in enumerate(clause_masks(new_raw, firsts, planted_gates)))
            for local in product(range(2), repeat=5):
                old_raw = exterior[:2] + local + exterior[2:]
                packed = [[TABLE[old_raw[j:j+3], f, s] << (5*j) for s in range(2)]
                          for j, f in enumerate(firsts)]
                for gates in product(range(2), repeat=7):
                    status = sum(item[s] for item, s in zip(packed, gates))
                    assert planted_status.bit_count() - status.bit_count() <= 1
                    assert (planted_status ^ status).bit_count() <= 15
                    alternatives += 1
    return boundary_cases, alternatives


def full_ring_comparisons():
    # Read the changed guard rows in a literal connected ternary ring. Additional
    # fixed private rows and one neutral probe exercise the exterior factor.
    rng = Random(27)
    tests = 0
    lam = F(15*A+3, 15*A+5)
    for k, twist in product((1, 2), range(3)):
        rho = F(W**k+2, W**k-1)
        ordinary = [mul(private(c), bridge(k)) for c in range(2)]
        probe = mul(private(1, probe=True), bridge(k, twist))
        for _ in range(48):
            old = tuple(rng.randrange(2) for _ in range(9))
            new = (*old[:2], 1, 0, 0, 0, 1, *old[-2:])
            firsts = tuple(rng.randrange(3) for _ in range(7))
            gates = tuple(rng.randrange(2) for _ in range(7))
            planted = tuple(1-new[j+f] for j, f in enumerate(firsts))
            old_blocks = clause_masks(old, firsts, gates)
            new_blocks = clause_masks(new, firsts, planted)
            rows = [(int(not (o & 1 << i)), int(not (v & 1 << i)))
                    for o, v in zip(old_blocks, new_blocks) for i in range(5)]
            rows += [(c, c) for c in (1, 0, 1, 1, 0)]
            rng.shuffle(rows)
            distance = sum(o != v for o, v in rows)
            old_z = trace_chain([ordinary[o] for o, v in rows] + [probe])
            new_z = trace_chain([ordinary[v] for o, v in rows] + [probe])
            assert F(new_z, old_z) >= lam * rho**(-2*distance)
            tests += 1
    return tests


def isolated_cycle():
    matrix = [[1, 1, 0], [1, 0, 1], [1, 0, 0]]
    probes = 0
    for n in range(3, 15):
        histogram = Counter()
        for raw in product(range(2), repeat=n):
            f = sum(not (raw[j] or raw[(j+1) % n] or raw[(j+2) % n]) for j in range(n))
            histogram[f] += 1
            probes += 1
        mat = power(matrix, n)
        assert histogram[0] == sum(mat[i][i] for i in range(3))
        assert histogram[1] == n * power(matrix, n-1)[2][2]
        for fugacity in (1, 2, 4):
            weighted = [*matrix[:2], [1, 0, fugacity]]
            mat = power(weighted, n)
            assert sum(mat[i][i] for i in range(3)) == sum(c*fugacity**f for f, c in histogram.items())
    lam = F(1, 7)
    for triple, first in product(product(range(2), repeat=3), range(3)):
        actual = sum(lam**TABLE[triple, first, s].bit_count() for s in (0, 1))
        expected = (2*lam if not any(triple) else
                    1+lam**2 if sum(triple) == triple[first] == 1 else 1+lam)
        assert actual == expected
    mat = power(matrix, 100)
    derivative = F(2*power(matrix, 99)[2][2], sum(mat[i][i] for i in range(3)))
    assert F(107, 1000) < derivative < F(109, 1000)
    return probes, derivative


def constants():
    # log 2 > 2/3 by its atanh series, enough for both moment estimates.
    assert F(201, 10) < F(64, 3) and F(142, 10) < F(48, 3)
    assert F(1, 7)-F(1, 64) > F(1, 8)
    assert F(7, 50)*sum(F(2, 5)**i/factorial(i) for i in range(4)) > F(1, 5)
    assert F(256, 5) > 48
    for n in range(400, 600):
        intervals = [tuple((7*j+i) % n for i in range(-2, 5)) for j in range(n//7)]
        assert len({site for interval in intervals for site in interval}) == 7*(n//7)


if __name__ == "__main__":
    repairs = repair_controls()
    boundaries, alternatives = planting_controls()
    rings = full_ring_comparisons()
    words, derivative = isolated_cycle()
    constants()
    print(f"Verified {repairs:,} marked repairs, {boundaries:,} boundary cases and {alternatives:,} local fillings.")
    print(f"Checked {rings} exact connected-ring weight ratios and {words:,} cyclic words.")
    print(f"Isolated active linear loss coefficient at n=100: {float(derivative):.10f}")
