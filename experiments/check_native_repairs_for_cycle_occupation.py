"""Check local raw-bit repairs and clamped private-edge sums on the trailing cycle."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

from interior_selector_marginal import W, bridge, mul, private
from native_loss_after_pin_reversal import trailing_rows
from selector_votes_after_pin_reversal import work_false
from transposing_a_strict_selector_majority import gate_loss, selector


BITS = range(2)
FAIL = (1, 1)


def gate_table():
    table = {}
    for t, x in product(BITS, repeat=2):
        assert work_false(t, "pin", x, 0, 0) == ({1} if x and not t else set())
    for t, a, b, c in product(BITS, repeat=4):
        costs = []
        for g in BITS:
            # A zero reward satisfies its row. The fifth test reads the two trailing names.
            cost = len(work_false(t, "clause", a, g, 0)) + int(g and not (b or c))
            assert cost == gate_loss(t, a, (b, c), g)
            costs.append(cost)
        pair = tuple(sorted(costs))
        assert pair in ((0, 1), (0, 2), FAIL)
        assert (pair == FAIL) == bool(t and not (a or b or c))
        table[t, a, b, c] = pair
    return table


def scopes(starts, phase):
    # Use the actual trailing-cover order, including rows that wrap at the end.
    cycle = trailing_rows(12)
    return {j: tuple(j + (v - (j + phase)) % 12 for v in cycle[(j + phase) % 12])
            for j in starts}


def gate_costs(table, rows, selectors, raw):
    return {j: table[selectors[j], *(raw[v] for v in row)] for j, row in rows.items()}


def reference_mass(pins, costs, raw, lam):
    pin_loss = sum(int(not pins[i] and raw[i]) for i in pins)
    return lam**pin_loss * prod(lam**a + lam**b for a, b in costs.values())


def good_repairs(table):
    checks = Counter()
    lam = Q(1, 1024)
    for passive, phase in product((False, True), range(3)):
        starts = range(-4 if passive else -2, 1)
        rows = scopes(starts, phase)
        sites = sorted({v for row in rows.values() for v in row})
        for free_flags in product(BITS, repeat=len(starts)-1):
            flags = dict(zip(starts, (*free_flags, int(not passive))))
            pins = {i: flags[i] for i in ((-2, -1, 0) if passive else (0,))}
            preimages = Counter()
            for values in product(BITS, repeat=len(sites)):
                x = dict(zip(sites, values))
                if (passive and not x[0]) or (not passive and any(x[i] for i in rows[0])):
                    continue
                y = dict(x)
                y[0] = int(not passive)
                if passive:
                    for j in (-2, -1):
                        if flags[j]:
                            y[j] = 1
                before, after = (gate_costs(table, rows, flags, v) for v in (x, y))
                # A newly failed active clause would cost a negative power of lambda.
                assert all(after[j] != FAIL or before[j] == FAIL for j in starts)
                if not passive:
                    assert before[0] == FAIL and after[0] != FAIL
                preimages[tuple(y[i] for i in sites)] += 1
                multiplicity = 4 if passive else 1
                local_bound = (lam if passive else 2*lam) * (1+lam)**len(starts)
                assert reference_mass(pins, before, x, lam) <= local_bound * reference_mass(pins, after, y, lam)
                checks["passive" if passive else "active"] += 1
            assert max(preimages.values()) <= multiplicity
    return checks


def bad_blocks(table):
    pins = dict(zip(range(-1, 5), (1, 0, 0, 1, 1, 1)))
    flags = dict(zip(range(-3, 5), (1, 1, 1, 0, 0, 1, 1, 1)))
    checked = 0
    ground_fractions = set()
    for phase, exterior in product(range(3), product(BITS, repeat=4)):
        raw = dict(zip((-3, -2, 5, 6), exterior))
        rows = scopes(flags, phase)
        ground = []
        total = failing = 0
        for values in product(BITS, repeat=6):
            raw.update(zip(pins, values))
            costs = gate_costs(table, rows, flags, raw)
            fails = not any(raw[j] for j in (0, 1, 2))
            if not raw[0] and not raw[1] and FAIL not in costs.values():
                ground.append(fails)
            mass = reference_mass(pins, costs, raw, Q(1, 1024))
            total += mass
            if fails:
                failing += mass
            checked += 1
        assert 5*failing > 2*total
        ground_fractions.add(Q(sum(ground), len(ground)))
    assert ground_fractions == {Q(3, 7), Q(1, 2)}
    # The original lambda^(gamma/16) <= 1/64 implies this bound for gamma <= 1.
    lam = Q(1, 4096)
    assert Q(3, 7) / ((1+128*lam)*(1+lam)**8) > Q(2, 5)
    return checked, sorted(ground_fractions)


def collar_checks():
    checked = 0
    for length, size in product((1, 2, 4), (1, 2)):
        low, high = W**length-1, W**length+2
        for controls in product(BITS, repeat=size):
            pairs = [private(c) for c in controls]
            isolated = prod(sum(map(sum, pair)) for pair in pairs)
            for defect in range(-1, size+1):
                matrix = bridge(length, int(defect == 0))
                for j, pair in enumerate(pairs, 1):
                    matrix = mul(mul(matrix, pair), bridge(length, int(defect == j)))
                for row in matrix:
                    for entry in row:
                        assert low**(size+1)*isolated <= entry <= high**(size+1)*isolated
                        checked += 1
    assert Q(101, 100)**(2*(6+8*5)) < 3 and Q(2, 5)/3 > Q(1, 8)
    return checked


def placements():
    seen = exceptions = 0
    for side in (12, 24, 48):
        n = side**2//2
        good = [selector(i//side, i % side) for i in range(n)]
        assert all(good[i] == selector(i//side+side//2, i % side) for i in range(n))
        # The next clause or the pin three steps ahead witnesses an inactive
        # clause's failure, except where a 011 row is followed by a 111 row.
        passive = [i for i in range(n) if not good[i]]
        assert all(good[(i+1) % n] for i in passive)
        seams = [i for i in passive if good[(i+3) % n]]
        assert len(seams) == side//12
        exceptions += len(seams)
        raw = [selector(i//side, i % side, True) for i in range(n)]
        clause = [selector(i//side+side//2, i % side, True) for i in range(n)]
        assert clause == raw
        bad = [i for i in range(0, n, 6)
               if tuple(raw[(i+j) % n] for j in range(-1, 5)) == (1, 0, 0, 1, 1, 1)
               and tuple(clause[(i+j) % n] for j in range(-3, 5)) == (1, 1, 1, 0, 0, 1, 1, 1)]
        assert len({(i+j) % n for i in bad for j in range(-1, 5)}) == 6*len(bad)
        assert len(bad) == n//18
        seen += len(bad)
    return seen, exceptions


if __name__ == "__main__":
    table = gate_table()
    print("Clamped active and passive repair comparisons", good_repairs(table))
    print("Adverse local assignments and zero-loss fractions", bad_blocks(table))
    print("Fixed trit endpoint sums, adverse windows and good-template seams", collar_checks(), placements())
