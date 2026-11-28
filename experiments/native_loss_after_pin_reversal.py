"""Exact controls for the late private-edge band and the trailing-cover repair."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial

from interior_selector_marginal import A, private


def exponent(u, v):
    return int(u == 0 and v != 0) - int(u == v and v != 0)


def check_envelopes():
    theta = F(341, 342)**2
    counts = 0
    for left_site, control, partner, exterior, shift in product((False, True), range(2), range(3),
                                                               range(3), range(3)):
        field = (1, 2, 2) if left_site else (1, 1, 1)
        center = [(x, partner) if left_site else (partner, x) for x in range(3)]
        weight = [w * (A + (u == control * v)) * (A + (x == (exterior + shift) % 3))
                  for x, (w, (u, v)) in enumerate(zip(field, center))]
        assert all(F(val, sum(weight)) >= theta * F(ref, sum(field)) for val, ref in zip(weight, field))
        counts += 1

    def mean(q):
        return 2 * q * (1 - 6 * q / 5) / 3

    q0 = F(999, 1000)
    both_upper = F(17, 15) * (1 - theta**2)
    both_lower = F(13, 15) * (1 - theta**2)
    one = 4 * (1 - q0) * (1 - theta)
    assert mean(q0) + both_upper + one < -F(1, 10) - F(1, 64)
    assert mean(F(1)) - both_lower - one > -F(4, 25) + F(1, 64)
    assert mean(F(19, 20)) + 4 * F(19, 20) * (1 - theta) < -F(1, 16)
    assert all(mean(q) - 4 * q * (1 - theta) > F(1, 32) for q in (F(1, 4), F(3, 4)))
    grid = (F(0), F(1, 4), F(3, 4), F(19, 20), q0, F(1))
    for q in grid:
        expectation = low = high = 0
        for refresh in product(range(2), repeat=2):
            left, right = refresh
            p = q**(left+right) * (1-q)**(2-left-right)
            certain = theta**(left+right)
            colors = [(F(1, 5), F(2, 5), F(2, 5)) if left else (1, 0, 0),
                      (F(1, 3),) * 3 if right else (1, 0, 0)]
            h = sum(colors[0][u] * colors[1][v] * exponent(u, v) for u, v in product(range(3), repeat=2))
            expectation += p*h
            low += p*(certain*h - (1-certain))
            high += p*(certain*h + (1-certain))
        assert expectation == mean(q)
        assert mean(q)-4*q*(1-theta) <= low <= high <= mean(q)+4*q*(1-theta)
        if q >= q0:
            assert -F(4, 25) + F(1, 64) <= low <= high <= -F(1, 10)-F(1, 64)
    return counts, len(grid)


def trailing_rows(n):
    clauses = []
    for j in range(n):
        row = [(j + k) % n for k in range(3)]
        first = next(x for x in row if x % 3)
        clauses.append((first, *(x for x in row if x != first)))
    return clauses


def body(clauses, raw, gates):
    rows = []
    for j, (first, a, b) in enumerate(clauses):
        x = (raw >> first) & 1
        s = (gates >> j) & 1
        local = (1, 1-x, s)
        for t, value in product(range(2), repeat=2):
            rows.append(int(local == (t, value, 1 - (t & value))))
        rows.append(int(s and not ((raw >> a) & 1 or (raw >> b) & 1)))
    return sum(v << j for j, v in enumerate(rows))


def check_repairs(n):
    clauses = trailing_rows(n)
    vals = {(x, s): body(clauses, x, s) for x, s in product(range(1 << n), repeat=2)}
    repairs = updates = 0
    for (raw, gates), before in vals.items():
        for i in range(n):
            for neighbor in ((raw ^ (1 << i), gates), (raw, gates ^ (1 << i))):
                after = vals[neighbor]
                added = (after & ~before).bit_count()
                removed = (before & ~after).bit_count()
                assert added + removed <= 3
                if added > removed:
                    assert F(added, 10) - F(4 * removed, 25) >= F(1, 25)
                updates += 1
        for j, (first, a, b) in enumerate(clauses):
            if before & (31 << (5*j)) == 0:
                continue
            cover = a if a % 3 == 0 else b
            with_cover = raw | (1 << cover)
            correct = 1 - ((raw >> first) & 1)
            new_gate = (gates & ~(1 << j)) | (correct << j)
            middle, end = vals[with_cover, gates], vals[with_cover, new_gate]
            assert middle & ~before == end & ~middle == 0
            assert (end & (31 << (5*j))) == 0 and end.bit_count() < before.bit_count()
            repairs += 1
    return updates, repairs


def microscopic_pin(shift):
    states = list(product(range(2), range(3), range(3)))

    def weight(state):
        x, u, v = state
        return private(1-x)[u][v] * (A + (v == (u+shift) % 3))

    kernel = defaultdict(dict)
    for state in states:
        moves = defaultdict(F)
        for site, size in enumerate((2, 3, 3)):
            choices = [(*state[:site], a, *state[site+1:]) for a in range(size)]
            total = sum(map(weight, choices))
            for choice in choices:
                moves[choice] += F(weight(choice), 3 * total)
        kernel[state] = moves
    dist = {(0, 0, 0): F(1)}
    records = {}
    for step in range(1, 19):
        new = defaultdict(F)
        for state, p in dist.items():
            for choice, q in kernel[state].items():
                new[choice] += p*q
        dist = new
        if step in (3, 18):
            records[step] = sum(p * exponent(u, v) for (_, u, v), p in dist.items())
    assert records[3] > 0 and records[18] < 0 and sum(dist.values()) == 1
    return records


def constants():
    lower_e = sum(F(1, factorial(j)) for j in range(8))
    upper_e = lower_e + F(9, 8 * factorial(8))
    assert F(27, 10) < lower_e < upper_e < F(68, 25)
    assert upper_e**4 * 8 < 450
    assert 96 * 2559 * 2 * (F(1, 3) + F(1, 81)) > 169000
    assert 4 / lower_e**5 + 39 * (5/lower_e**165 + 1/lower_e**30) < F(3, 100)
    # exp(-169000/(8600 gamma))/gamma is increasing for 0 < gamma <= 1/2.
    assert 56 / lower_e**39 < F(1, 2 * 450 * 2000)
    assert F(1, 25) + F(45, 512) * F(41, 20) < F(2, 9)
    assert 8 * F(41, 20) / 20000 < F(1, 1000)
    assert F(1, 4) + F(54, 1000) < F(1, 2)


if __name__ == "__main__":
    conditionals, means = check_envelopes()
    updates, repairs = map(sum, zip(*(check_repairs(n) for n in (3, 6))))
    constants()
    print(f"Verified {conditionals} endpoint conditionals and {means} exact reference-envelope means.")
    print(f"Checked {updates:,} native heat-bath alternatives and {repairs:,} damaged-clause repairs.")
    for shift in range(3):
        record = microscopic_pin(shift)
        print(f"Single private pair, twist {shift}, mean exponent at 3 and 18 updates: "
              f"{float(record[3]):.6f}, {float(record[18]):.6f}")
