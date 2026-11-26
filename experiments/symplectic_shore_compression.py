"""Finite independent oracle for binary affine logical ports, compression and shared cuts."""
from collections import Counter
from itertools import combinations
from random import Random

from css_regular_recognition import recover
from shortened_css_readouts import (
    basis, css_chart, graph_word, legal, linear, parity, perp, proj, q, rank, span, state, symp,
)


def dimension(words):
    return len(words).bit_length()-1


def joined(x, y, a, b):
    # Concatenate coordinate pairs encoded as the low x bits and the high y bits.
    return ((x & ((1 << a)-1)) | ((y & ((1 << b)-1)) << a) |
            ((x >> a) << (a+b)) | ((y >> b) << (2*a+b)))


def ports(words, X, Y, n):
    space = [(proj(w, X, n), proj(w, Y, n)) for w in words]
    ax, ay = space[0]
    kx = {x ^ ax for x, y in space if y == ay}
    ky = {y ^ ay for x, y in space if x == ax}
    table = {}
    for x, y in space:
        label = min(k ^ x for k in kx)
        A, B = table.setdefault(label, (set(), set()))
        A.add(x)
        B.add(y)
    assert all(len(A) == len(kx) and len(B) == len(ky) for A, B in table.values())
    assert sum(len(A)*len(B) for A, B in table.values()) == len(words)
    return ax, kx, ky, table


def logical_quotient(a, small, n):
    full = {v for v in range(1 << (2*n)) if all(not symp(v, k, n) for k in small)}
    extra = []
    for v in sorted(full):
        if v not in span(basis(small) + extra):
            extra.append(v)
    cosets = []
    for p in range(1 << len(extra)):
        w = a ^ linear(extra, p)
        cosets.append({w ^ k for k in small})
    Q = [q(next(iter(C)), n) for C in cosets]
    assert all(all(q(v, n) == h for v in C) for C, h in zip(cosets, Q))
    return cosets, Q


def quadratic_chart(Q):
    dim = dimension(Q)
    e = dim//2
    u = Q.index(0)

    def extend(images):
        j = len(images)
        if j == dim:
            return images
        s = 1 << j
        for t in range(1, 1 << dim):
            if t in span(images) or q(t, e) != Q[u ^ s]:
                continue
            if any(symp(t, h, e) != Q[u ^ s ^ (1 << i)] ^ Q[u ^ s] ^ Q[u ^ (1 << i)]
                   for i, h in enumerate(images)):
                continue
            out = extend(images + [t])
            if out is not None:
                return out
        return None

    images = extend([])
    result = [linear(images, p ^ u) for p in range(1 << dim)]
    assert [q(w, e) for w in result] == Q
    return result


def transfer(u, w, e):
    return u ^ w ^ (u if symp(u, w, e) else 0)


def small_shore(ax, kx, table, xl, yl, e, b):
    cosets, Q = logical_quotient(ax, kx, xl)
    by_rep = {min(c): p for p, c in enumerate(cosets)}
    allowed = {p for p, C in enumerate(cosets) if any(legal(w, xl) for w in C)}
    even = {p for p, w in enumerate(Q) if not w}
    assert len(even) == (4**e + 2**e)//2
    absent = even - allowed
    if e == 1:
        assert not absent
    if e == 2:
        assert len(absent) <= 1
    if (e, b) not in ((1, 2), (2, 3)):
        return
    chart = quadratic_chart(Q)
    actual = {by_rep[l] for l in table}
    if e == 2:
        exceptional = next(iter(absent & actual), None)
        if exceptional is None:
            exceptional = min(even - actual)
        image = chart[exceptional]
        chart = [transfer(15, transfer(image, w, e), e) for w in chart]
        assert chart[exceptional] == 15
    reduced = {joined(chart[by_rep[l]], y, e, yl) for l, (A, B) in table.items() for y in B}
    assert all(q(w, e + yl) == 0 for w in reduced)
    assert e + yl - dimension(reduced) == 3
    for l, (A, B) in table.items():
        assert any(legal(w, xl) for w in A) == legal(chart[by_rep[l]], e)
    assert any(legal(w, e+yl) for w in reduced) == any(
        any(legal(x, xl) for x in A) and any(legal(y, yl) for y in B) for A, B in table.values())


def pair_profile(table, idx, n):
    actual = {l for l, states in table.items() if any(legal(w, n) for w in states[idx])}
    even = [l for l, states in table.items() if not q(next(iter(states[idx])), n)]
    recorded = set()
    for p, t in combinations(even, 2):
        line = table[p][idx] | table[t][idx]
        assert n-dimension(line) == 2 and all(not q(w, n) for w in line)
        first = next((w for w in sorted(line) if legal(w, n)), None)
        if first is not None:
            recorded.add(p if first in table[p][idx] else t)
    unknown = set(even) - recorded
    if len(unknown) >= 2:
        assert actual == recorded
    assert len(actual-recorded) <= 1
    return len(unknown) == 1


def run_tests():
    rng = Random(557301)
    types = Counter()
    unresolved = 0
    for n in (6, 7, 8):
        for _ in range(36):
            rows = [0]*n
            for i, j in combinations(range(n), 2):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            P = []
            while len(P) < 3:
                p = rng.randrange(1 << n)
                if p not in span(P):
                    P.append(p)
            seed = rng.randrange(1 << n)
            words = [graph_word(rows, x ^ seed) for x in perp(P, n)]
            for _ in range(9):
                sample = list(range(n))
                rng.shuffle(sample)
                k = rng.randrange(2, n-1)
                X, Y = sample[:k], sample[k:]
                ax, kx, ky, table = ports(words, X, Y, n)
                eX = len(X) - dimension(kx)
                eY = len(Y) - dimension(ky)
                if eX > eY:
                    X, Y = Y, X
                    ax, kx, ky, table = ports(words, X, Y, n)
                    eX, eY = eY, eX
                b = dimension(table)
                assert eX + eY == 3+b and b <= 2*eX
                if not 1 <= b <= 3:
                    continue
                types[b, eX, eY] += 1
                for left, right in table.values():
                    assert {q(w, len(X)) for w in left} == {q(w, len(Y)) for w in right}
                if eX <= 2:
                    small_shore(ax, kx, table, len(X), len(Y), eX, b)
                if eY == 3:
                    unresolved += pair_profile(table, 1, len(Y))
                if eX == 3:
                    unresolved += pair_profile(table, 0, len(X))
    assert len(types) == 6
    return sorted(types.items()), unresolved


def no_exception_gadget():
    n = 3
    cs, qs = logical_quotient(0, {0, 7}, n)
    good = [p for p, C in enumerate(cs) if any(legal(w, n) for w in C)]
    assert good == [p for p, h in enumerate(qs) if not h]
    return len(cs), len(good)


def strict_three_cut():
    rows = [118, 225, 57, 84, 205, 135, 27, 50]
    P = [54, 186, 13]
    n = len(rows)
    assert recover(rows) is None
    dirs = basis(graph_word(rows, x) for x in perp(P, n))
    assert css_chart(dirs, n) is None
    homogeneous = span(dirs)
    assert all(len({state(w, i, n) for w in homogeneous}) == 4 for i in range(n))
    for h in range(1, 1 << (n-1)):
        X = [i for i in range(n) if h >> i & 1]
        Y = [i for i in range(n) if not h >> i & 1]
        if min(len(X), len(Y)) < 2:
            continue
        assert rank(rows[i] & ~h for i in X) >= 2
        connectivity = rank(proj(w, X, n) for w in dirs) + rank(proj(w, Y, n) for w in dirs) - len(dirs)
        assert connectivity >= 3
    X, Y = [1, 2, 5, 6], [0, 3, 4, 7]
    counts = []
    for d in range(8):
        words = [graph_word(rows, x) for x in range(1 << n)
                 if sum(parity(x & p) << i for i, p in enumerate(P)) == d]
        ax, kx, ky, table = ports(words, X, Y, n)
        assert (len(kx), len(ky), len(table)) == (2, 2, 8)
        pair_profile(table, 0, 4)
        pair_profile(table, 1, 4)
        combined = sum(sum(legal(x, 4) for x in A) * sum(legal(y, 4) for y in B)
                       for A, B in table.values())
        assert combined == sum(legal(w, n) for w in words)
        counts.append(combined)
    assert counts == [6, 0, 8, 7, 4, 6, 7, 6]
    return counts


if __name__ == '__main__':
    print('shared dimensions / sorted defects, cut totals; singly unresolved profiles', run_tests())
    print('full no-exception two-logical-site gadget, all / legal labels', no_exception_gadget())
    print('prime fully surjective non-CSS fiber, three-cut populations', strict_three_cut())
