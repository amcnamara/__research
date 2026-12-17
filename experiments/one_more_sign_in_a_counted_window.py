"""Full directions versus separate row copies on the actual old layout.

Every window is a distinct measured position. --full checks both signed
prints after changing a single old occurrence.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from random import Random
from sys import argv
from unittest.mock import patch

import reading_the_first_success_in_a_list_of_switched_clause_tests as lists

base, N, P = lists.base, lists.N, lists.P
X, ALL, parity = lists.X, lists.ALL, lists.parity


def no_run(p, r):
    # At deficit d each independent suffix can be extended except
    # for a 2^-d event. Its shortening then has a truncated geometric law.
    current = {r: 1}
    for i in range(p):
        nxt = Counter()
        for d, n in current.items():
            m = r-d
            if d > 1:
                nxt[d-1] += n*((1 << r) - (1 << m))
            nxt[r] += n
            for j in range(1, m+1):
                nxt[r-j] += n << (j-1)
        old = sum(n*F(4, 3)**d for d, n in current.items())
        new = sum(n*F(4, 3)**d for d, n in nxt.items())
        assert new <= old*(1 << r)*F(15, 16)
        current = nxt
    return sum(current.values())


def compare_windows():
    r = 3
    trans = Counter()
    # For real direction triples the AND over each window is evaluated
    # on all eight translated corners. The sum is its determinant.
    site = [7 << i for i in range(P-2)]
    signals = [sum(((x & mask) == mask) << i for i, mask in enumerate(site))
               for x in X]
    for a, b, c in product(X, repeat=3):
        cube = 0
        for v in (0, a, b, c, a^b, a^c, b^c, a^b^c):
            cube ^= signals[v ^ 19]
        rows = [(a>>i&1)+2*(b>>i&1)+4*(c>>i&1) for i in range(P)]
        bits = sum((base.rank(rows[i:i+3]) == 3) << i for i in range(P-2))
        assert cube == bits
        trans[cube] += 1
    assert trans[0] == no_run(P, r)
    print("triples, no independent fixed window, none among all shifts",
          sum(trans.values()), sum(n for t, n in trans.items() if not t & 9), trans[0])
    for r in (2, 3, 5, 10, 20):
        p = 100
        ans = F(no_run(p, r), 1 << (p*r))
        bd = F(4, 3)**r*F(15, 16)**p
        assert ans <= bd
        print("rank, exact probability and inequality (rounded)", r, float(ans), float(bd))


class Windows(base.Old):
    def __init__(self, setting):
        super().__init__(2, 6, P, setting)
        # Extra old pairs supplied by the small ancestor are quadratic.
        pairs = {(i, j): w for i, j, w in self.final}
        self.window = [self.gate("and", pairs[i, i+1], self.switched[i+2])
                       for i in range(P-2)]


def received(full):
    ref = Windows(0)
    rng = Random(1928)
    words = [1 + 2*Windows(x).inverse(0) for x in X]
    for _ in range(100):
        raw = [rng.getrandbits(25) for _ in range(ref.n+1)]
        cols = list(map(base.physical.fold, raw))
        if all(cols[j] & 1 for j in ref.window):
            break
    else:
        raise AssertionError
    addr = [base.dot(cols, w) for w in words]
    # Compute the initial low-degree equation from the public masks.
    # Use only a reference value at the zero setting and raw switch signs.
    bits = []
    for x in X:
        a = base.dot(cols, 2*ref.inverse(0)+1) & 1
        for i, j in enumerate(ref.switched):
            a ^= (cols[j] & 1) * (x>>i&1)
        for i, j, w in ref.final:
            a ^= (cols[w]&1) * (x>>i&1) * (x>>j&1)
        bits.append(a)
    tests = [sum(a << x for x, a in enumerate(bits))]
    tests.extend(sum(((x>>i&7) == 7) << x for x in X) for i in range(P-2))
    hits = [sum(t>>x&1 for t in tests) for x in X]
    assert [c % 2 for c in hits] == [a&1 for a in addr]
    const, report, cells, path, _ = lists.best(addr, tests)

    def use_parity(v):
        return max(range(128), key=lambda m: base.score(addr, [m]*N,
            [x for x in X if hits[x] % 2 == v])[2])
    mask = [use_parity(i) for i in range(2)]
    count = [mask[h % 2] for h in hits]
    ones = sum((u % 2) << i for i, u in enumerate(addr))

    def bias(r):
        return abs(r.bit_count()-2*(r&ones).bit_count())

    def corr(perm):
        rest = ALL
        gain = 0
        for j in perm:
            gain += bias(rest & tests[j])
            rest &= ~tests[j]
        return gain+bias(rest)
    best = max(corr(order) for order in permutations(range(len(tests))))
    print("old positions, clauses, length, order and best bit numerator",
          ref.n, len(ref.rows), len(tests), path, best)
    print("diagonal results", [base.score(addr, a, X) for a in (const, report, count)])
    assert best < N
    pairs = [(x, x^(1<<i)) for x in X for i in range(P)
             if parity((const[x]^report[x])&base.CHANGES[addr[x]&7])
             and parity(report[x]&base.CHANGES[addr[x]&7])
             and not parity(report[x^(1<<i)]&base.CHANGES[addr[x^(1<<i)]&7])]
    assert pairs
    print("adjacent settings", [(x, addr[x], cells[x], hits[x]) for x in pairs[0]])
    if full:
        with patch.object(base, "Complete", Windows):
            base.physical_pair(raw, addr, [const, report, count])


if __name__ == "__main__":
    compare_windows()
    received("--full" in argv)
