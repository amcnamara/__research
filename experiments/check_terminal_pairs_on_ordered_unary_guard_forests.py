"""Independent full-word checks for disjoint terminal tests."""
from itertools import product, combinations
from random import Random

from terminal_pairs_on_ordered_unary_guard_forests import (
    Forest, hash_family, laminar_choices, terminal_word
)


def good(g, t, w):
    return all(not w >> i & 1 or ((m & w).bit_count() ^ b) & 1
               for i, (m, b) in enumerate(g)) and all(
        sum((w >> p) & (w >> q) & 1 for p, q in edges) & 1
        for _, _, edges in t)


def check(g, tests):
    got = terminal_word(g, tests)
    assert got is None or good(g, tests, got)
    assert (got is not None) == any(good(g, tests, w) for w in range(1 << len(g)))
    if got is not None:
        assert all(sum((got >> p) & (got >> q) & 1 for p, q in es) == 1
                   for _, _, es in tests)
    return got is not None


def order(g):
    f = Forest(g)
    for p, q in combinations(f.order, 2):
        if f.block[p] is not None and f.block[q] is not None:
            assert f.rank[f.block[p]] >= f.rank[f.block[q]]
    for p in f.order:
        assert len(f.traces[p]) <= len(g).bit_length()
        for q in f.order:
            if f.traces[q][-1] in f.traces[p]:
                assert bool(f.path[p] >> q & 1) == (f.rank[p] >= f.rank[q])


def guards(j, n):
    return [(0, 1), (0, 0)] + [(1 << i, b) for i in range(j, n) for b in (0, 1)]


def exhaustive():
    # Reverse blocker order at arbitrarily mixed sign patterns.
    tally = 0
    for g in product(*(guards(j+1, 6) for j in range(6))):
        order(g)
        tally += 1
    print("ordered forests", tally)
    # All endpoint guards, two common internal slots with every guard.
    trials = wins = 0
    for left in product(guards(4, 6), repeat=4):
        for tail in product(guards(5, 6), guards(6, 6)):
            for t in ([(0, 0, [(0, 1), (2, 3)])],
                      [(0, 0, [(1, 0)]), (0, 0, [(2, 3)])]):
                trials += 1
                wins += check(left+tail, t)
    print("six flags, feasible", trials, wins)


def relay():
    for p, q in product(range(1, 5), repeat=2):
        # Four shared thresholds in slots 4..7 in reverse activation order.
        g = [(1 << (8-p), 0), (0, 1), (1 << (7-q), 1) if q < 4 else (0, 1),
             (0, 1), (32, 0), (64, 0), (128, 0), (0, 1)]
        t = [(0, 0, [(0, 1)]), (0, 0, [(2, 3)])]
        assert check(g, t) == (p <= q)
    for b in range(2):
        g = [(16, 0), (0, 1), (16, b), (0, 1), (0, 1)]
        assert terminal_word(g, t) == (None if b else 31)
    assert terminal_word([], []) == 0
    assert terminal_word([], [(0, 0, [])]) is None
    for g, t in [([(4, 0), (0, 1), (0, 1)], [(0, 0, [(0, 2)])]),
                 ([(6, 0), (0, 1), (0, 1)], [(0, 0, [(0, 1)])]),
                 ([(0, 1)]*3, [(0, 0, [(0, 1), (0, 2)])])]:
        try:
            terminal_word(g, t)
        except ValueError:
            continue
        raise AssertionError("accepted an unsupported interface")
    print("threshold table", 10, "off-diagonal", 6)


def random_tests():
    rng = Random(629171)
    yes = total = many = 0
    for n in range(6, 15):
        for turn in range(220):
            s = 2*rng.randint(2, min(6, (n-1)//2))
            g = [rng.choice(guards(max(i+1, s), n)) for i in range(n)]
            if turn % 2:
                g = [(0, 1) if gb == (0, 0) else gb for gb in g]
            endpoints = list(range(s))
            rng.shuffle(endpoints)
            t = [(0, 0, []) for _ in range(rng.randint(1, min(4, s//2)))]
            for j in range(s//2):
                row = j if j < len(t) else rng.randrange(len(t))
                t[row][2].append(tuple(endpoints[2*j:2*j+2]))
            many += sum(len(es) >= 2 for _, _, es in t) >= 2
            yes += check(g, t)
            total += 1
    print("mixed trees, feasible, multiple nonsingletons", total, yes, many)


def collision():
    g = [(0, 1)]*512
    g[0] = 1 << 511, 0
    g[1] = 1 << 510, 0
    g[4] = 1 << 511, 1
    t = [(0, 0, [(0, 2), (1, 3)]), (0, 0, [(4, 5)])]
    stats = {}
    w = terminal_word(g, t, stats)
    assert good(g, t, w) and w == (1 << 510) + 58
    assert stats == dict(hashes=3, profiles=3)
    print("hash collision then witness", stats)
    # Every distinct pair in this finite width, across every odd multiplier.
    hits = {}
    for digest in hash_family(128, 4):
        by = {}
        for i, y in enumerate(digest):
            for j in by.setdefault(y, []):
                hits[i, j] = hits.get((i, j), 0)+1
            by[y].append(i)
    assert max(hits.values()) <= 2
    # Membership sets {0,1} and {1,2} cannot come from two rooted subtrees.
    assert not list(laminar_choices([{(0,): [0]}, {(0, 1): [1]}, {(1,): [2]}]))
    assert len(list(laminar_choices([{(0,): [0]}, {(0, 1): [1]}, {(): [2]}]))) == 1


if __name__ == "__main__":
    relay()
    collision()
    exhaustive()
    random_tests()
