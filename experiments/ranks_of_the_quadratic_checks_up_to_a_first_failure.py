"""Exact controls for conditioning signs on a conjunction of quadratic gates."""
from itertools import combinations
from random import Random


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def wedge(n, a, b):
    return sum((((a >> i & 1)*b) ^ ((b >> i & 1)*a)) << (n*i)
               for i in range(n))


def polar_rank(n, word):
    return rank(word >> (n*i) & ((1 << n) - 1) for i in range(n))


def cube(rows):
    C = [0]
    for r in rows:
        C.extend(x ^ r for x in C[:])
    return C


def all_offsets():
    n = 6
    basis = [wedge(n, 1 << i, 1 << j) for i, j in combinations(range(n), 2)]
    ranks = {x: polar_rank(n, x) for x in cube(basis)}
    assert len(ranks) == 1 << 15
    tight = small = 0
    # beta=1/2, use integer scaling. A shift may come from other equations.
    D = cube(wedge(n, 1 << i, 2 << i) for i in range(0, n, 2))
    for a in ranks:
        modes = [ranks[x ^ a] for x in D]
        q = sum(1 << (n-r) for r in modes)
        right = (5**3) << (n-6)
        assert q <= right
        tight += (q == right)
        small = max(small, sum(r <= 1 for r in modes))
    print("independent edge products: all offsets, attaining maximum, low ranks",
          len(ranks), tight, small)


def shortest():
    rng = Random(1803)
    cases = extremal = high = 0
    # Include a high-rank direction that must not be silently counted as
    # a small generator in the second case.
    for n in (8, 10):
        for k in (2, 4):
            for _ in range(40):
                a = list(range(n))
                rng.shuffle(a)
                pairs = [wedge(n, 1 << i, 1 << j) for i, j in zip(a[::2], a[1::2])]
                R = pairs + [wedge(n, rng.getrandbits(n), rng.getrandbits(n))
                             for _ in range(2)]
                R.append(sum(pairs))
                full = set(cube(R))
                ranks = {x: polar_rank(n, x) for x in full}
                assert any(v > k for v in ranks.values())
                D = [x for x, r in ranks.items() if 0 < r <= k]
                target = n-2
                # Breadth-first walk to the first sum above target rank.
                bags, level = {0: ()}, {0}
                while True:
                    fresh = {}
                    for x in level:
                        for y in D:
                            if x ^ y not in bags:
                                fresh[x ^ y] = bags[x] + (y,)
                    assert fresh
                    bags.update(fresh)
                    level = set(fresh)
                    hits = [x for x in fresh if ranks[x] > target]
                    if hits:
                        break
                G = bags[hits[0]]
                assert len(G)*k > target
                C = cube(G)
                assert len(C) == len(set(C))
                assert all(ranks[x] > k for i,x in enumerate(C) if i.bit_count() >= 2)
                for offset in full:
                    light = sum(2*ranks[x ^ offset] <= k for x in C)
                    assert light <= 2
                    cases += 1
                    high += (light == 0)
                    extremal += (light == 2)
    assert extremal and high
    print("shortest sums: offsets, tight, empty", cases, extremal, high)


def prefix_sums():
    rng = Random(888)
    n = 7
    linear = list(range(1, 1 << n))
    checked = 0
    for j in range(60):
        # Affine mixing, including new output bits. A zero test is a gate.
        rows = [tuple(rng.choice(linear) for _ in range(3)) for _ in range(8)]
        signs = rng.randrange(256)
        histogram = [0]*256
        for x in range(1 << n):
            def bit(i):
                return (x & i).bit_count() & 1
            err = signs ^ sum(((bit(a) & bit(b)) ^ bit(c)) << i
                              for i,(a,b,c) in enumerate(rows))
            histogram[err] += 1
            # Every failure beyond the first has a unique earlier FIRST failure.
            count = 0
            for i,k in combinations(range(8), 2):
                count += (err % (2 << i) == (1 << i) and (err >> k) & 1)
            assert count == max(0,err.bit_count()-1)
            checked += 1
        fourier = [sum(v*(-1)**((a & y).bit_count()) for a,v in enumerate(histogram))
                   for y in range(256)]
        for i in range(9):
            for b in range(1 << i):
                direct = sum(histogram[b::1 << i])
                assert sum(fourier[y]*(-1)**((b & y).bit_count())
                           for y in range(1 << i)) == (1 << i)*direct
    print("pointwise first-failure decompositions, signed prefixes", checked, 60*511)


if __name__ == "__main__":
    all_offsets()
    shortest()
    prefix_sums()
