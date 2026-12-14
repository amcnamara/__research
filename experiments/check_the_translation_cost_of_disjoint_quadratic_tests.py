"""Finite tests on original guards and raw quadratic terms, without polar advice."""

from itertools import combinations, product
from collections import Counter
from math import prod
from random import Random

from disjoint_matching_tests_on_colored_choices import Choice
from one_guard_readouts_by_binary_group_products import Evaluation as Affine, accepts, truth
from ordered_quadratic_tests_by_translation import Evaluation, Translation, find


def evaluate(test, word):
    c, linear, pairs = test
    return truth((linear, c), word) ^ (sum(word >> i & word >> j & 1 for i, j in pairs) % 2)


def binary_rank(values):
    pivots = {}
    for x in values:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def shifted_rank(n, tests):
    vals = [all(evaluate(t, x) for t in tests) for x in range(1 << n)]
    return binary_rank(sum(vals[x ^ y] << y for y in range(1 << n))
                       for x in range(1 << n))


def random_responses():
    draw = Random(1442)
    hits = feasible = 0
    for n in range(2, 8):
        for trial in range(36):
            guards = [(draw.randrange(1 << (n-i-1)) << (i+1), draw.randrange(2))
                      for i in range(n)]
            tests = [(draw.randrange(2), draw.randrange(1 << n),
                      [e for e in combinations(range(n), 2) if draw.randrange(2)])
                     for _ in range(1+trial % 3)]
            activity = [draw.randrange(16) for _ in guards]
            check = Evaluation(guards, tests, activity, 4)
            ring = check.ring
            assert shifted_rank(n, tests) <= ring.dim
            for t, b in zip(tests, ring.blocks):
                assert shifted_rank(n, [t]) == (b.dim if b.forms or t[1] else t[0])
            raw = {}
            attainable = False
            for choices in range(1 << n):
                x, w = 0, 1
                for i in reversed(range(n)):
                    z = choices >> i & 1
                    x |= (z * truth(guards[i], x)) << i
                    w = ring.field.mul(w, activity[i] ^ 1 ^ z)
                ok = all(evaluate(test, x) for test in tests)
                assert ring.response(ring.delta(x)) == ok
                attainable |= ok
                for i in ring.delta(x):
                    raw[i] = raw.get(i, 0) ^ w
            assert check.out == {i: w for i, w in raw.items() if w}
            feasible += int(attainable)
            x = check.witness()
            if x is not None:
                assert accepts(guards, [], x) and all(evaluate(q, x) for q in tests)
                hits += 1
    print('216 full responses, attainable, witnesses', feasible, hits)


def density():
    edges = list(product(range(32), range(32, 64)))
    a = (1 << 32)-1
    free = [(0, 1)]*64
    g = Random(43)
    for wrong in (0, 1):
        tests = [(0, 0, edges), (wrong, a, [])]+[(0, 1 << i, []) for i in range(4)]
        ev = Evaluation(free, tests, [g.randrange(256) for _ in free], 8)
        y = ev.witness()
        assert ev.ring.dim == 128 and (y is None) == bool(wrong)
        if y is not None:
            assert all(evaluate(t, y) for t in tests)
        print('1024 terms, five affine, dimension, weight', ev.ring.dim,
              None if y is None else y.bit_count())
    # Under the affine pin both terms are identical at every control word.
    def term(i, z):
        a = Affine(free[:3], [(6, 1), (1, 0), (1 << i, 0)], z, 4)
        return a.out[a.target]
    z = [2, 3, 4]
    assert term(1, z) == term(2, z) != term(2, [2, 3, 5])
    tests = [(1, 6, []), (0, 0, [(0, 1), (0, 2)])]
    assert Evaluation(free[:3], tests, z, 4).witness() is None
    # All entries of the translated truth matrix are computed on these blocks.
    tests = [(0, 0, [(0, 1)]), (0, 0, [(2, 3), (4, 5)]), (0, 0, [(6, 7), (8, 9)])]
    assert shifted_rank(10, tests) == Translation(10, tests, 3).dim == 144
    print('activity mismatch', term(1, z), term(2, [2, 3, 5]), 'disjoint rank 144')


def single():
    def guards(i):
        return [(v << (i+1), b) for v in range(1 << (3-i)) for b in (0, 1)]
    for rows in product(*map(guards, range(4))):
        words = [x for x in range(16) if accepts(rows, [], x)]
        for j in (1, 2, 3):
            pairs = [(0, j), tuple(i for i in range(1, 4) if i != j)]
            actual = any(evaluate((0, 0, pairs), x) for x in words)
            assert actual == any(x & (1 << i) and x & (1 << k) for i, k in pairs for x in words)
    chain = [(2 << i, 0) for i in range(5)]+[(0, 1)]
    pair = [(0, 0, [(2, 3), (4, 5)]), (0, 0, [(0, 1)])]
    assert accepts(chain, [], 63)
    assert not any(accepts(chain, [], x) and all(evaluate(t, x) for t in pair) for x in range(64))
    assert find(chain, pair, lambda _: 2) is None
    print('3072 one-matching OR checks, chain has simultaneous products but no XOR witness')


def equality():
    cases = 0
    for r in range(1, 9):
        n = max(4, 2*r)
        tests = [(0, 0, [(2*i, 2*i+1) for i in range(r)])]
        for x, y in product(range(n), repeat=2):
            guards = []
            for i in range(r):
                a = x if r == 1 else (x % 2 if x//2 == i else 2)
                b = y if r == 1 else (y % 2 if y//2 == i else 3)
                guards.extend((0, 1 ^ ((a ^ b) >> t & 1)) for t in range(2))
            w = find(guards, tests, lambda _: 2)
            assert (w is not None) == (x == y)
            cases += 1
    print('sharp one-matching equality cases', cases)


def colored():
    g = Random(993)
    fresh = Random(793)
    trials = Counter()
    def checked(c):
        for attempt in range(6):
            x = find(c.guards, c.tests, (fresh if attempt else g).getrandbits)
            if x is not None:
                trials[attempt+1] += 1
                return x
        trials[0] += 1
        return None
    edges = list(product(range(2), repeat=2))
    for mask in range(16):
        allowed = {(0, 1): [e for i, e in enumerate(edges) if mask >> i & 1]}
        c = Choice([2, 2], allowed)
        x = checked(c)
        assert bool(mask) == (x is not None)
        if mask:
            assert c.decode(x) in allowed[0, 1]
    for d in range(2):
        c = Choice([2, 1, 1], {(0, 1): [(0, 0)], (0, 2): [(d, 0)], (1, 2): [(0, 0)]})
        x = checked(c)
        assert (x is None) == bool(d)
    yes = count = 0
    pairs = list(combinations(range(3), 2))
    for mask in range(4096):
        table = {p: [e for j, e in enumerate(edges) if mask >> (4*i+j) & 1]
                 for i, p in enumerate(pairs)}
        c = Choice([2]*3, table)
        possible = [w for w in product(range(2), repeat=3)
                    if all((w[i], w[j]) in table[i, j] for i, j in pairs)]
        for w in possible:
            assert c.decode(c.lift(w)) == w
        yes += bool(possible)
        count += len(possible)
        if mask % 127 == 4 or mask == 4095:
            x = checked(c)
            assert (x is not None) == bool(possible)
            if x is not None:
                assert c.decode(x) in possible
    print('colored 16 + conflict pair, 4096 tables, yes, all lifts', yes, count)
    print('trials to hit, zero for no hit', dict(trials))
    n = 16
    c = Choice([n]*3, {p: list(product(range(n), repeat=2)) for p in pairs})
    assert c.decode(c.lift((7, 15, 14))) == (7, 15, 14)
    print('complete side 16, flags, height, test dimension (not allocated)',
          len(c.guards), max(c.depths), prod(2+2*len(t[2]) for t in c.tests))


if __name__ == '__main__':
    random_responses()
    density()
    single()
    equality()
    colored()
