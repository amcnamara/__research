"""Exact signed histories of two reset implementations.

All matrices use computational-basis order, with the low h bits mixed.
Supply --physical to reparse and check all signed writer rows on all candidates.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, bad, source
from sampling_a_prefix_through_shared_coherent_memory import original_scores


def parity(x):
    return x.bit_count() & 1


def mix(x, m):
    assert m % 2 == 0
    return x ^ ((1 << m)-1 if parity(x) else 0)


def triangular(m):
    size = 1 << m
    for mask in (lambda w: 0, lambda w: parity(w)*(size-1), lambda w: mix(w, m)):
        # The old reset register is zero. Sum all histories by emitted label.
        counts = Counter(mask(w) for w in range(size))
        p = F(sum(t*t for t in counts.values()), size**2)
        assert p == F(1, len(counts))
        # In the class, choosing w2 determines the only possible r2.
        hits = sum(mask(w) ^ mask(w2) == 0 for w in range(size) for w2 in range(size))
        assert p == F(hits, size**2)
        print("triangular width, classes, tap, old and new second moments", m, len(counts), p, size*p, p)


def bent(x, m):
    return (-1)**sum(((x >> i) & 3) == 3 for i in range(0, m, 2))


def emitted(m, h, twist, r, c):
    """Emit A U A |r>, where U in context one is a signed partial Walsh.

    Amplitudes scaled by sqrt(2^h). The context-zero branch emits |r>.
    """
    q, bound = mix(r, m), 1 << h
    assert mix(q, m) == r and (h >= 2 or not twist)
    if not c:
        return {r: 1 << (h//2)}
    return {mix((q & -bound) | u, m):
            (-1)**(parity(q & u) ^ (twist and parity((q^u) & 3)))
            for u in range(bound)}


def overlap(a, b):
    if len(a) > len(b):
        a, b = b, a
    return sum(x*b.get(k, 0) for k, x in a.items())


def experiment(m, h, twist):
    assert 0 <= h <= m and h % 2 == m % 2 == 0
    n, bound, scale = 1 << m, 1 << h, 1 << (h//2)
    classes = defaultdict(list)
    records, signs, vectors = {}, {}, [Counter(), Counter()]
    for key in product(range(n), range(2)):
        r, c = key
        tag = emitted(m, h, twist, r, c)
        records[key] = tag
        signs[key] = bent(mix(r, m), m)
        classes[mix(r, m) >> h].append(key)
        assert all(mix(e, m) >> h == mix(r, m) >> h for e in tag)
        assert sum(a*a for a in tag.values()) == bound
        for y in (0, 1):
            for e, a in tag.items():
                vectors[y][e] += signs[key]*(-1)**(y*c)*a
    direct = tuple(F(sum(a*a for a in v.values()), 4*n*bound) for v in vectors)
    assert direct == (1-twist, int(twist))

    # Exact conditional reverse: the first history fixes a coset. Draw
    # a label uniformly there, draw c, then reverse the label transformation.
    # Check the marginal after forgetting the label, separately in each coset.
    for group in classes.values():
        assert len(group) == 2*bound
        counts = Counter()
        for r, c in group:
            for e, a in records[r, c].items():
                counts[r, c] += a*a
        assert all(counts[i] == bound for i in group)
        # For each recorded string the inverse row is normalized, at each c.
        for c in (0, 1):
            rowmass = Counter()
            for r, b in group:
                if b == c:
                    for e, a in records[r, b].items():
                        rowmass[e] += a*a
            assert len(rowmass) == bound and set(rowmass.values()) == {bound}

    # Complete Gram matrix. Scale entries by bound, before the last H.
    square = absolute = 0
    signed = [0, 0]
    for i, u in product(records, repeat=2):
        gram = overlap(records[i], records[u])
        common = mix(i[0], m) >> h == mix(u[0], m) >> h
        if i[1] == u[1]:
            assert gram == (i == u)*bound
        else:
            assert abs(gram) == common*scale
        if not common:
            assert not gram
            continue
        value = signs[i]*signs[u]*gram
        signed[0] += value
        signed[1] += value*(-1)**(i[1]^u[1])
        absolute += abs(value)
        square += value**2
    # 2*n equally likely inputs, 2*bound choices within each class.
    count = 4*n*bound
    assert tuple(F(v, count) for v in signed) == direct
    assert F(square, count) == bound
    assert F(square, (2*n)**2)*F(n, bound)**2 == n
    assert F(absolute, count) == F(1+scale, 2)
    print("m,h,twist,class size,taps,moment,minimum atomic moment",
          m, h, int(twist), 2*bound, *direct, bound, F(absolute, count)**2)
    return direct


def all_four_signs():
    # h = 2, two uniforms per side. The four terms in the rectangle
    # do not use independent signs. Retain repeated rows and columns.
    signs = list(product((-1, 1), repeat=4))
    for f, g in product(signs, repeat=2):
        values = {(u, v): f[u]*g[v]*(-1)**parity(u & v)
                  for u, v in product(range(4), repeat=2)}
        phi = F(sum(values.values()), 8)
        taps = []
        for y in (0, 1):
            a = [2*f[u]+(-1)**y*sum((-1)**parity(u & v)*g[v] for v in range(4))
                 for u in range(4)]
            taps.append(F(sum(t*t for t in a), 64))
        assert taps == [(1+phi)/2, (1-phi)/2]
        counts = Counter(sum(values[u, v] for u in (a, b) for v in (c, d))
                         for a, b, c, d in product(range(4), repeat=4))
        assert F(sum(s*n for s, n in counts.items()), 512) == phi
        moment = F(sum(s*s*n for s, n in counts.items()), 1024)
        assert moment-phi*phi == (4-phi*phi+2*(1-phi*phi))/4
    print("all four-address sign pairs", len(signs)**2)


def propagation(rows, bit):
    # Public growing example: compute either explicit tree extension.
    edges = {tuple(sorted([a-1, b-1])): val for ((a, _), (b, val)) in rows[:-2:2]}
    y = [bit]
    for j in range(5):
        y.append(y[-1] ^ edges[j, j+1])
    return tuple(y)


def physical():
    for mode in CASES:
        rows = source(3, mode)
        scores = original_scores(rows, mode, 6)
        outputs = []
        for twist in (False, True):
            law = experiment(4, 2, twist)
            y = propagation(rows, law.index(1))
            outputs.append(scores[y])
            assert (not scores[y]) == (not bad(rows, y))
        assert outputs == {"one": [6, 0], "both": [0, 0], "none": [12, 6]}[mode]
        print(mode, "actual signed losses", outputs)


if __name__ == "__main__":
    all_four_signs()
    for m in (4, 6, 8):
        triangular(m)
        for h in (0, 2, m):
            for twist in range(1+(h > 0)):
                experiment(m, h, bool(twist))
    if "--physical" in sys.argv:
        physical()
