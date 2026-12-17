"""Stationary shuffle summaries, adaptive readings and a pruned search.

All permutations in the first check are equiprobable. 'free' in the
second check counts active signs for which either completion is allowed.
A failed omission hits a forbidden position. The two experiments use
different small parameters and all their probabilities are rational.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb
from random import Random


def transcript(order, x, u, a):
    unseen = list(range(7))
    observed = 0
    i = a+u
    visited = []
    for _ in range(3):
        slot = unseen.pop(i % len(unseen))
        visited.append(slot)
        j = order[slot]
        b = (x >> j) & 1
        observed |= (1 << j) & 31
        i = i+2*j+1+(u+1)*b
    return x & observed, observed, tuple(visited)


def replay():
    # There are five active signs and two inactive labels, with three
    # inspections. Use two reply bits. Both descriptions are chosen
    # before the four fresh modes u, which can change every next index.
    scores = [0, 0]
    total = 0
    by_mode = [[0]*4 for _ in range(4)]
    for order in permutations(range(7)):
        visits = [[[transcript(order, x, u, a) for a in range(4)]
                   for u in range(4)] for x in range(32)]
        # Placement alone. The second description also uses the hidden
        # signs to prefer leaving zeros in an uninspected position.
        placement = max(range(4), key=lambda a:
                        sum(len({v[u][a] for v in visits}) for u in range(4)))
        sign = [min(range(4), key=lambda j: sum((x ^ mode[j][0]).bit_count()
                                               for mode in view))
                for x, view in enumerate(visits)]
        for u in range(4):
            traces = [v[u] for v in visits]
            sizes = [Counter(v[a] for v in traces) for a in range(4)]
            for a in range(4):
                assert all(count == 1 << (5-pat.bit_count())
                           for (_, pat, _), count in sizes[a].items())
                by_mode[u][a] += len(sizes[a])
            for j, prior in enumerate([[placement]*32, sign]):
                cells = Counter((a, v[a]) for a, v in zip(prior, traces, strict=True))
                assert len(cells) <= sum(map(len, sizes))
                if not j:
                    assert len(cells) == len(sizes[placement])
                scores[j] += len(cells)
            total += 32
    predicted = sum(F(comb(5, j)*comb(2, 4-j), comb(7, 4)*2**j)
                    for j in range(2, 5))
    assert all(F(t*4, total) == predicted for row in by_mode for t in row)
    real = [F(t, total) for t in scores]
    assert max(real) <= 4*predicted < 1 and min(real) > predicted
    print("fixed, placement, with signs, replay bound", predicted, *real, 4*predicted)


def probabilities(n, take, free, bad, k, g):
    # A zero-probability path has already failed, so omit it.
    p = [F(comb(free, j)*comb(n-free-bad, take-j), comb(n, take))
         for j in range(g+1)]
    z = F(g, k*k) if not bad else F(1, 2)
    rate_power = sum(w*z**j for j, w in enumerate(p))
    # Rational rounding in the exact finite control, adjusting the
    # cumulative budget by at most a bit and an omitted tail.
    b = [0]
    for h in range(1, k+1):
        e = 0
        while (2**e*rate_power**h)**k < z**(h*g):
            e += 1
        b.append(e)
    return p, z, b


def good(k, g, h, t):
    # Width two. The proof at growing k uses a different upper barrier.
    return t <= g and h*g <= k*t <= h*g+2*k


def paths(k, g, p, b):
    # Exact first and second moments, without assuming a fresh budget
    # on replicated prefixes. Entries are suffix means at one fixed node.
    dp = [{g: F(1)}]
    sec = [{g: F(1)}]
    for h in reversed(range(k)):
        width = 2**(b[h+1]-b[h])
        nxt, nxt2 = {}, {}
        for count in range(g+1):
            if not good(k, g, h, count):
                continue
            total = sum(w*dp[0].get(count+i, 0)
                        for i, w in enumerate(p))
            two = sum(w*sec[0].get(count+i, 0)
                      for i, w in enumerate(p))
            nxt[count] = width*total
            nxt2[count] = width*two + width*(width-1)*total**2
        dp.insert(0, nxt)
        sec.insert(0, nxt2)
    # Compare with an independent sum sorted by first disagreement.
    cross = F(0)
    mean = F(0)
    siblings = [F(0)]*k
    for x in product(range(g+1), repeat=k):
        if sum(x) != g or not all(good(k, g, h, sum(x[:h])) for h in range(k+1)):
            continue
        prob = F(1 << b[k])
        for j in x:
            prob *= p[j]
        mean += prob
        if not prob:
            continue
        cross += prob
        for h in range(k):
            width = 2**(b[h+1]-b[h])
            expected = F(width-1, width)*dp[h][sum(x[:h])]
            siblings[h] = max(siblings[h], expected)
            cross += prob*expected
    assert mean == dp[0][0] and cross == sec[0][0]
    assert max(siblings) <= 2 and cross <= (1+2*k)*mean
    return mean, cross


def forest(seed, n, take, free, bad, k, g, b):
    # One binary affine hash per slot and depth. Its outputs at distinct
    # prefixes of equal length are pairwise independent 64-bit words.
    rng = Random(seed)
    tapes = [[rng.getrandbits(64*n) for _ in range(b[h]+1)]
             for h in range(1, k+1)]

    def subset(h, node):
        r = tapes[h-1][0]
        while node:
            j = (node & -node).bit_length()
            r ^= tapes[h-1][j]
            node &= node-1
        keys = [(r >> (64*j)) & ((1 << 64)-1) for j in range(n)]
        if len(set(keys)) != n:
            return None
        return sorted(range(n), key=keys.__getitem__)[:take]

    open_nodes = [(0, 0)]
    visited = 0
    for h in range(1, k+1):
        partial = []
        width = 1 << (b[h]-b[h-1])
        for node, count in open_nodes:
            for enlarged in range(node*width, (node+1)*width):
                visited += 1
                indices = subset(h, enlarged)
                if indices is None or any(free <= j < free+bad for j in indices):
                    continue
                t = count+sum(j < free for j in indices)
                if good(k, g, h, t):
                    partial.append((enlarged, t))
        open_nodes = partial
    # The reader only gets a terminal index and the public tapes.
    if open_nodes:
        leaf = open_nodes[0][0]
        slots = [(h, j) for h in range(1, k+1)
                 for j in subset(h, leaf >> (b[k]-b[h]))]
        assert len(slots) == k*take
        assert not any(free <= j < free+bad for _, j in slots)
        assert sum(j < free for _, j in slots) == g
    return len(open_nodes), visited


def small_trees():
    k, g = 4, 6
    for free, bad in [(16, 0), (12, 2)]:
        args = (64, 16, free, bad, k, g)
        p, z, b = probabilities(*args)
        mean, cross = paths(k, g, p, b)
        results = [forest(i, *args, b) for i in range(1024)]
        print("free, forbidden, tilt, cumulative lengths", free, bad, z, b)
        print("ideal mean, square, success bound",
              *(round(float(u), 7) for u in (mean, cross, mean**2/cross)))
        print("hits of 1024, peak expansions", sum(j > 0 for j, _ in results),
              max(x for _, x in results))


if __name__ == "__main__":
    replay()
    small_trees()
