"""Price distinct addresses directly and try to replace each short difference.

A candidate normalized word is the XOR of the two chosen short lifts.
All vectors and matrix columns use zero-based little-endian masks.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb

from derandomizing_high_rank_affine_proposals_for_the_prism_pair import (
    preimage, projected, public_test,
)

TWIN = (21, 67, 21, 74, 28, 168, 224, 162)+tuple(256*sum(1 << ((j+i) % 8)
                                                         for i in range(3)) for j in range(8))
SIX = (13, 146, 196, 28, 8240, 4384, 584, 33920, 259, 49664, 9728, 18434, 6176, 14336, 17409, 33088)


def cubic(columns):
    assert all(c.bit_count() == 3 for c in columns)
    assert all(sum(c >> i & 1 for c in columns) == 3 for i in range(len(columns)))


def image(cols):
    a = [0]
    for c in cols:
        a += [x ^ c for x in a]
    return a


def scores(cols):
    costs = {}
    short = {}
    for z, s in enumerate(image(cols)):
        w = z.bit_count()
        costs[s] = min(costs.get(s, len(cols)), w)
        if w <= 2:
            short[z] = s
    return costs, short


def redundant(z, kernel):
    for k in kernel:
        # One absent position is allowed when the change still saves weight.
        if k and (k & ~z).bit_count() <= 1 and (z ^ k).bit_count() < z.bit_count():
            yield k


def replace(short, kernel):
    table = defaultdict(set)
    differences = defaultdict(set)
    counts = Counter()
    for x, s in short.items():
        for y, t in short.items():
            table[s ^ t].add(s)
            z = x ^ y
            if not any(redundant(z, kernel)):
                differences[s ^ t].add(z)
            for k in redundant(z, kernel):
                u, v = x, y
                if (x ^ k).bit_count() <= x.bit_count():
                    u ^= k
                else:
                    v ^= k
                assert u.bit_count() <= x.bit_count() and v.bit_count() <= y.bit_count()
                assert (short[u], short[v]) == (s, t)
                assert u ^ v == z ^ k
                counts[(k & ~z).bit_count()] += 1
    assert table.keys() == differences.keys()
    print("ordered pairs, changes with zero or one hole", len(short)**2, counts)
    return table, differences


def census():
    cubic(TWIN)
    c = TWIN[:2]+TWIN[3:]
    assert TWIN[0] == TWIN[2] and len(set(c)) == 15
    raw, old = scores(TWIN)
    costs, short = scores(c)
    assert raw == costs and len(raw) == 16384
    full = image(c)
    K = [x for x, s in enumerate(full) if s == 0]
    assert K == [0, 15]
    allraw = image(TWIN)
    T, U = replace(old, [x for x, s in enumerate(allraw) if s == 0])
    I, Z = replace(short, K)
    assert I == T
    def ways(words): return sum((s ^ t) == 30 for s in words.values() for t in words.values())
    assert (len(set(short.values())), len(I[30]), ways(old), ways(short)) == (118, 10, 18, 12)
    assert Z[30] == {51, 60}
    print("distinct targets, distinct addresses, shift 30", len(T),
          len(set(short.values())), len(I[30]), ways(old), ways(short))
    high = F()
    best = None
    checks = 0
    for positions in ((4, 5, 6, 7), (0, 1, 4, 5), (7, 8, 9, 10), (0, 4, 5, 6), (0, 1, 2), (0, 4, 5, 6, 7, 8)):
        generators = [c[i] for i in positions]
        V = set(image(generators))
        H = {x for x, s in enumerate(full) if s in V}
        assert len(H) == 2*len(V)
        # An arbitrary information set built without inspecting any target.
        P = 0
        for i in range(len(c)):
            if len({x & (P | (1 << i)) for x in H}) > 1 << P.bit_count():
                P |= 1 << i
        assert len(H) == 1 << P.bit_count()
        for sig, good in I.items():
            # Bucket addresses by the least member of their translated space.
            # Missing buckets have zero success.
            buckets = Counter(min(s ^ v for v in V) for s in good)
            peak = max(buckets.values())
            prob = F(peak, len(V))
            tail = F()
            ranks = []
            for z in sorted(Z[sig]):
                outside = len({x & ~z for x in H})
                u = outside.bit_length()-1
                j = z.bit_count()
                a = j+u-P.bit_count()
                assert outside == 1 << u and 0 <= (z & ~P).bit_count() <= a <= j
                cutoff = 2-(j+1)//2
                ranks.append(u)
                tail += F(sum(comb(u, i) for i in range(min(u, cutoff)+1)), outside)
            assert prob <= len(K)*tail
            if prob/tail > high:
                high = prob/tail
                best = (positions, sig, prob, tail)
            if sig == 30:
                print("shift 30", positions, sorted(buckets.items()), ranks, "charge", 2*tail)
            # Apply the point-mass cap at each integer deficit.
            for deficit in range(len(V).bit_length()):
                sharp = min(1, F(peak << deficit, len(V)))
                assert sharp <= min(1, (1 << deficit)*2*tail)
            checks += 1
    assert high == 2 and checks == 10146
    print("directions and targets", checks, "peak ratio to uncharged tail", high, best)


def obstruction():
    cubic(SIX)
    full = image(SIX)
    k, = [x for x, s in enumerate(full) if x and s == 0]
    assert k == 17093 and k.bit_count() == 6
    x, y = 5, 192
    assert (k & ~(x ^ y)).bit_count() == 2
    assert (x ^ k).bit_count() == (y ^ k).bit_count() == 4
    assert ((x ^ y) ^ k).bit_count() == 2
    assert (full[x], full[y]) == (201, 34504)
    print("two holes", x, y, x ^ y, (x ^ y) ^ k, full[x], full[y])
    _, short = scores(SIX)
    assert [j for j in short if short[j] == 201] == [x]
    assert [j for j in short if short[j] == 34504] == [y]
    _, Z = replace(short, [0, k])
    assert Z[full[x] ^ full[y]] == {x ^ y, (x ^ y) ^ k}


def public_list():
    # A rank-128 direction misses one certain support position. The
    # most concentrated possible restriction misses the successful word.
    n = 512
    C = SIX+tuple(sum(1 << (16+(i+j) % 496) for j in range(3)) for i in range(496))
    cubic(C)
    direction = C[16:144]
    y, K, P = preimage(C, C[0], direction)
    assert K == [17093] and y in (1, 1 ^ K[0])
    assert P == ((1 << 128)-1) << 16 | 1 << 14
    assert all(z & ~P for z in (1, 1 ^ K[0]))
    stats = {}
    assert projected(C, C[0], direction, 0, 0, n, stats) is None
    print('strict cover fails', stats)
    stats = {}
    assert public_test(C, C[0], direction, n, 0, stats) == 1
    assert stats['b'] == 1 and stats['h'] == 129 and stats['blocks'] == 2
    # A nontrivial center outside the direction charges one more
    # position to both arms. The only alternative is a six-bit toggle.
    extra = 1 << 8
    assert all(min((w ^ v).bit_count() for v in (0, K[0])) == w.bit_count()
               for w in (0, extra, 1, extra | 1))
    print("rank-128 positive", stats, float(F(sum(comb(128, i) for i in range(64)), 1 << 128)))

    # Change the target to one requiring 256 positions among the
    # invertible circulant coordinates.
    shift = 0
    for x in C[144:400]:
        shift ^= x
    assert public_test(C, shift, direction, n, 0, {}) is None


def tilts():
    # Sweep the allowed misses and all affine field restrictions.
    count = 0
    for C in (SIX, TWIN, TWIN[:2]+TWIN[3:]):
        Y = image(C)
        K = [x for x, s in enumerate(Y) if not s]
        for L in ((0, 2, 4), (1, 3, 9, 12, 14), (5, 6, 7, 8)):
            V = [C[i] for i in L]
            for z in (0, 1, 14, 37, 214, 789, 2045, 12475, 32767):
                target = Y[z]
                y, null, P = preimage(C, target, V)
                assert {z ^ v for v in K} == {y ^ v for v in image(null)}
                choices = set(image(V))
                H = [x for x, s in enumerate(Y) if s in choices]
                assert len({x & P for x in H}) == len(H) == 1 << P.bit_count()
                e = min(((z ^ v) & ~P).bit_count() for v in K)
                for c in range(4):
                    stats = {}
                    budget = P.bit_count()+e+(1+len(null))*(e//(c+1))
                    u = projected(C, target, V, e, c, budget, stats)
                    assert u is not None and Y[u] == target and u.bit_count() <= budget
                    assert stats['blocks'] <= 1+e//(c+1)
                    count += 1
    print('basis restriction comparisons', count)


def bias():
    # The true endpoint of the binomial argument needs both prices.
    C = TWIN[:2]+TWIN[3:]
    _, short = scores(C)
    E = image(C)
    reach = set(short.values())
    V = set(image(C[4:8]))
    A = {x ^ 21 for x in V}
    hit = {s for s in A if s in reach and s ^ 3773 in reach}
    assert hit == {21, 189} and len(A) == 16
    z, = [i for i, s in enumerate(E) if s == 3773 and i.bit_count() <= 4]
    H = {x for x, s in enumerate(E) if s in V}
    assert z == 273 and z.bit_count() == 3 and len({x & ~z for x in H}) == 16
    for loss in range(5):
        picked = sorted(A, key=lambda s: (s not in hit, s))[:16 >> loss]
        prob = F(len(hit.intersection(picked)), len(picked))
        assert prob == min(1, F(2*(1 << loss), 16))
        print("deficit and exact hit probability", loss, prob)


if __name__ == "__main__":
    census()
    bias()
    obstruction()
    public_list()
    tilts()
