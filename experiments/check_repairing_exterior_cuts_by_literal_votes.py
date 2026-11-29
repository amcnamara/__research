"""Reproduce the vote repair and an opposing orientation on the same signed edge requests."""

from collections import defaultdict
from fractions import Fraction
from math import isqrt
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from global_exterior_cuts_on_balanced_pivot_rows import GroupedCycleLift, global_word
from repairing_exterior_cuts_by_literal_votes import repair_from_clauses, repair_received


def euler_orient(rows, plant):
    # Orient each edge of an Eulerian component in closed trails. At zero a
    # negative exterior literal is true. Restore the few edges essential to the plant.
    joined = defaultdict(list)
    result = list(rows)
    flips = set()
    for i, (_, a, b) in enumerate(rows):
        if (a < 0) != (b < 0):
            joined[abs(a)].append((abs(b), i))
            joined[abs(b)].append((abs(a), i))
    assert all(len(edges) % 2 == 0 for edges in joined.values())
    used = set()
    for root in joined:
        at = root
        while joined[at]:
            other, i = joined[at].pop()
            if i in used:
                continue
            used.add(i)
            p = rows[i][0]
            result[i] = (p, -at, other)
            if literal_score((result[i],), plant):
                result[i] = rows[i]
                flips.add(i)
            at = other
        assert at == root
        # A vertex can still have trails after a prior root is processed.
    assert len(used) == sum((a < 0) != (b < 0) for _, a, b in rows)
    assert literal_score(result, plant) == 0
    return result, flips


def main():
    rng = Random(100029)
    lift = GroupedCycleLift(256, 1)
    pivots = set(range(1, lift.pivots + 1))
    swaps = [(p, 3) for p in range(1, lift.pivots + 1, 127)]
    rows, plant = lift.signing("weak", rng, swaps)
    assert literal_score(rows, plant) == 0
    base = global_word(rows, pivots)
    assert base.costs == (28770, 28770)
    cases = [rows]
    noisy = list(rows)
    for i in rng.sample(range(len(rows)), len(rows)//2048):
        p, a, b = noisy[i]
        noisy[i] = (-p, -a, -b)
    cases.append(noisy)
    # Concentrate the full perturbation budget at one originally flipped site.
    site = next(v for v, bit in plant.items() if bit and v not in pivots)
    focused = list(rows)
    incident = [i for i, (_, a, b) in enumerate(rows) if site in (abs(a), abs(b))]
    for i in incident[:len(rows)//2048]:
        p, a, b = rows[i]
        focused[i] = (-p, -a, -b)
    cases.append(focused)
    hostile, exceptions = euler_orient(rows, plant)
    cases.append(hostile)
    assert len(exceptions) <= len(swaps)
    assert all((a < 0) ^ (b < 0) == (x < 0) ^ (y < 0)
               for (_, a, b), (_, x, y) in zip(rows, hostile))
    costs = []
    for table in cases:
        received, rename = transformed(table, rng)
        named = {abs(rename[v]) for v in pivots}
        cost, word = repair_from_clauses(received, named)
        assert literal_score(received, word) == cost
        costs.append(cost)
    assert costs[0] == 0 and all(32*c < 3*len(rows) for c in costs[:3])
    assert costs[3] == 28770
    d = 30720000
    bound = Fraction(101, 2048) + Fraction(2, 100)*(1+Fraction(959, 961))
    bound += Fraction(2*(isqrt(d-1)+1)+3, d)
    assert bound < Fraction(9, 100) < Fraction(3, 32)
    print("Weak rows, swaps, restored Euler edges, four literal costs, upper bound",
          len(rows), len(swaps), len(exceptions), costs, float(bound))
    small = GroupedCycleLift(1, 1)
    source, _ = small.signing("failing", rng)
    native = 0
    for mode in (False, True):
        raw = [r for block in print_native(source, mode)[2] for r in block]
        printed, rename = transformed(raw, rng)
        cost, word = repair_received(printed, {abs(rename[p]) for p in range(1,31)})
        assert cost == 0 and literal_score(printed, word) == 0
        native += len(printed)
    print("Renamed microscopic rows scored on the two printers", native)


if __name__ == "__main__":
    main()
