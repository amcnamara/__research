"""The lower control for the support of a robust public collision.

The binary table chooses an approximate labeling of a short list of *distinct*
positions with multiplicities. This finite checker uses the conditional means
of the covering algorithm. It exhausts small local patterns, not the polynomial
field splitter on arbitrarily long inputs.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb


def hit(position, label, weight, p, q, table):
    bad = sum(w for h, (i, w) in enumerate(zip(position, weight))
              if (table >> i ^ label >> h) & 1)
    return bad*q <= p*sum(weight)


def build(u, r, t, p, q):
    """Cover each restriction on r of the u positions, with total weight ≤ t."""
    assert 0 < r <= min(u, t) and 0 < 2*p < q
    conditions = []
    for cuts in combinations(range(1, t+1), r):
        weights = tuple(x-y for x, y in zip(cuts, (0,)+cuts))
        allowed = sum(1 << label for label in range(1 << r)
                      if hit(range(r), label, weights, p, q, 0))
        # Every type of weight has the stated unweighted-ball exponent.
        assert allowed.bit_count()*(t+1) >= comb(r, p*r//q)
        conditions.append((weights, allowed))

    @lru_cache(None)
    def branches(j, vector, label, live):
        # Number of successful completions if bits 0,...,j-1 have been set.
        d = sum(i < j for i in vector)
        have = sum(((live >> i) & 1) << h for h, i in enumerate(vector[:d]))
        hits = sum((label >> (have | k << d)) & 1 for k in range(1 << (r-d)))
        return hits << (u-j-r+d)

    def translates(allowed, value):
        return sum(((allowed >> (x ^ value)) & 1) << x for x in range(1 << r))

    tests = [(where, value, weight, translates(allowed, value))
             for where in combinations(range(u), r)
             for value in range(1 << r)
             for weight, allowed in conditions]

    table = []
    pending = tests.copy()
    while pending:
        x = 0
        mass = sum(branches(0, S, A, 0) for S, _, _, A in pending)
        for j in range(u):
            totals = [sum(branches(j+1, S, A, x | (b << j)) for S, _, _, A in pending)
                      for b in range(2)]
            assert sum(totals) == mass
            b = int(totals[1] > totals[0])
            x |= b << j
            mass = totals[b]
        assert mass > 0
        new = [a for a in pending if not (a[3] >> sum(((x >> i) & 1) << j
                                                        for j, i in enumerate(a[0]))) & 1]
        assert len(new)+mass == len(pending)
        table.append(x)
        pending = new
    # Independent checks on weighted Hamming distances, including an
    # unweighted design tested against the heavier coordinates below.
    assert all(any(hit(S, value, w, p, q, y) for y in table) for S, value, w, _ in tests)
    return table, tests


def main():
    unit, checks = build(8, 4, 4, 1, 4)
    all_weights, full = build(8, 4, 6, 1, 4)
    missed = Counter()
    for S, value, w, _ in full:
        if not any(hit(S, value, w, 1, 4, y) for y in unit):
            missed[sum(w)] += 1
    print('unit', len(checks), len(unit), 'weighted', len(full), len(all_weights),
          'unit dictionary failures by weight', sorted(missed.items()))
    assert len(checks) == 1120 and len(full) == 16800
    assert missed and missed[4] == 0
    print('weighted dictionary', all_weights)


if __name__ == '__main__':
    main()
