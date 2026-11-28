"""Connected proper SAT rows, literal transitions, and finite controls for the core barrier."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import exp
from random import Random

from anchored_independent_center_trap import zero_gauge
from repairing_printed_failed_clauses import failed, walk
from two_block_raw_spin_search import loss


def pin_rows(core, u, v, dummy):
    rows = [(-core, u, v)]
    for a, b in ((0, 1), (1, 0), (1, 1)):
        guard = (-u if a else u, -v if b else v)
        rows.extend([guard+(dummy,), guard+(-dummy,)])
    return rows


def build(lanes, rng):
    n = 5*lanes
    rows, arcs = [], [[] for _ in range(n)]
    for i in range(n):
        rows.extend(pin_rows(i+1, n+1+3*i, n+2+3*i, n+3+3*i))
    for part in range(5):
        for delta in range(1, 5):
            order = list(range(lanes))
            rng.shuffle(order)
            for j, v in enumerate(order):
                arcs[part*lanes+j].append(((part+delta) % 5)*lanes+v)
    for i, neighbors in enumerate(arcs):
        for j, k in (neighbors[:2], neighbors[2:]):
            rows.append((-i-1, j+1, k+1))
    return rows, arcs


def charge(x, u, v):
    return x*(8+3*(u+v)-2*u*v)  # units of 1/8


def local_checks():
    count = 0
    rows = pin_rows(1, 2, 3, 4)
    for word in product((0, 1), repeat=4):
        x, u, v, dummy = word
        bad = [row for row in rows if failed(row, word)]
        assert len(bad) == int(bool(x or u or v))
        summed = 0
        for row in bad:
            for lit in row:
                after = list(word)
                after[abs(lit)-1] ^= 1
                summed += charge(*after[:3])-charge(x, u, v)
                count += 1
        assert summed == -2*x
    for helpers in product((0, 1), repeat=6):
        weights = [charge(1, *helpers[i:i+2]) for i in (0, 2, 4)]
        assert -weights[0]+weights[1]+weights[2] >= 4
        count += 1
    return count


def subset_checks(lanes, cap, rng):
    rows, arcs = build(lanes, rng)
    n = len(arcs)
    assert len(rows) == 9*n and max(Counter(abs(v) for r in rows for v in r).values()) == 7
    assert all(len(set(map(abs, r))) == 3 for r in rows)
    assert loss([0]*(4*n), rows) == 0
    reached = {0}
    while True:
        more = reached | {j for i in reached for j in arcs[i]}
        if more == reached:
            break
        reached = more
    assert len(reached) == n
    checked, positive = 0, 0
    for size in range(1, cap+1):
        for e in combinations(range(n), size):
            occupied = set(e)
            inside = sum(j in occupied for i in e for j in arcs[i])
            wrong = [int(i in occupied) for i in range(n)]
            full = wrong+[0]*(3*n)
            outward = loss(full, rows[7*n:])
            assert loss(full, rows) == size+outward
            assert outward >= 2*size-inside
            if 3*inside <= 4*size:
                assert F(outward, 6)-F(size, 12) >= F(size+outward, 60)
                positive += 1
            checked += 1
    return checked, positive


def main():
    rng = Random(676051)
    local = local_checks()
    subsets = [subset_checks(2, 5, rng), subset_checks(4, 3, rng)]
    theta = F(1, 128)
    assert float(theta)*9/8*exp(1.5*float(theta)) < 1/60
    assert 16*exp(1)*5**(4/3)*2**(-32/3) < 1/4
    rows, arcs = build(20, rng)
    n = len(arcs)
    gauge, signed, _, _ = zero_gauge(rows)
    zero = [0]*(4*n)
    witness = [gauge[i] for i in range(1, 4*n+1)]
    assert loss(witness, signed) == 0 and loss(zero, signed)*8 >= len(rows)
    assert sum(witness[:n])*16 >= n
    out, native, used = walk(signed, zero, F(len(rows), 32), 100*n, rng)
    assert native == loss(out, signed)
    print(f"{local} local flip and helper-table checks, (tested core sets, certified) {subsets}")
    print(f"Degree-seven control: {len(rows)} rows, initial loss {loss(zero, signed)}, "
          f"{used} flips, final native loss {native}")


if __name__ == "__main__":
    main()
