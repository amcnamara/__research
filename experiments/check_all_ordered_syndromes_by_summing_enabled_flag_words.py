"""Independent GF(4) enabled-word and reverse residual census."""

from functools import lru_cache, reduce
from itertools import product
from operator import xor

from one_guard_readouts_by_binary_group_products import Evaluation, find

from a_short_fair_clock_for_ordered_guard_syndromes import (
    OrbitEvaluation,
    blocks,
    evaluate,
    normal,
    parameters,
    point,
    squares,
    tower,
)

# alpha^2=1+alpha
T = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def guards(m):
    return product(
        *(
            tuple((j << (i + 1), b) for j in range(1 << (m - 1 - i)) for b in (0, 1))
            for i in range(m)
        )
    )


def feasible(F, outputs):
    words = [[] for _ in range(1 << len(outputs))]
    for x in range(1 << len(F)):
        E = sum(
            (sum(x >> j & 1 for j in range(i + 1, len(F)) if a >> j & 1) + b) % 2 << i
            for i, (a, b) in enumerate(F)
        )
        if not x & ~E:
            r = sum(((x & a).bit_count() % 2) << j for j, a in enumerate(outputs))
            words[r].append((x, E))
    return words


def monomials(fiber):
    # Weight of x is T^x times all (1+T_i) on the enabled zero flags.
    terms = set()
    for x, E in fiber:
        rest = E ^ x
        y = rest
        while True:
            terms ^= {x | y}
            if not y:
                break
            y = (y - 1) & rest
    return tuple(sorted(terms))


@lru_cache(None)
def products(z):
    M = [1]
    for t in z:
        M.extend([T[t][u] for u in M])
    return M


@lru_cache(None)
def remaining(x, E, z, j):
    y = 1
    for i in range(j):
        if E >> i & 1:
            y = T[y][z[i] ^ 1 ^ (x >> i & 1)]
    return y


def direct(fiber, z):
    # Given nonzero total weight, re-sum from scratch after every pin.
    live = fiber
    for i in reversed(range(len(z))):
        trial = [p for p in live if not (p[0] >> i & 1)]
        if reduce(xor, (remaining(x, E, z, i) for x, E in trial), 0):
            live = trial
        else:
            live = [p for p in live if p[0] >> i & 1]
    ((x, _E),) = live
    return x


def audit(F, A):
    W = feasible(F, A)
    P = list(map(monomials, W))
    assert [bool(p) for p in P] == [bool(w) for w in W]
    hits = [0] * len(P)
    G = [(a, j % 2) for j, a in enumerate(A)]
    for z in product(range(4), repeat=len(F)):
        M = products(z)
        e = Evaluation(F, G, z, 2)
        for i, p in enumerate(P):
            v = reduce(xor, (M[h] for h in p), 0)
            assert e.out[i] == v
            w = e.witness(i)
            assert w == (direct(W[i], z) if v else None)
            hits[i] += int(v != 0)
    for p, h in zip(P, hits):
        if p:
            d = max(v.bit_count() for v in p)
            assert h >= 3**d * 4 ** (len(F) - d)
    return len(P), sum(bool(p) for p in P), sum(hits)


def census(m, As):
    s = [0, 0, 0]
    for F in guards(m):
        for A in As:
            a, b, c = audit(F, A)
            s[0] += a
            s[1] += b
            s[2] += c
    print(m, len(As), s, flush=True)
    return s


def simple():
    # Each marginal can be uniform while the XOR stays invisible.
    F = [(0, 1)] * 2
    A = [(3, 0)]
    assert [x for x, E in feasible(F, [3])[1]] == [1, 2]
    assert all(find(F, A, lambda d, t=t: t) is None for t in range(8))
    for m in (1, 2, 3):
        F = [(2 << i, 0) for i in range(m - 1)] + [(0, 1)]
        d = (4 * m - 1).bit_length()
        q = 1 << d
        hits = 0
        for z in product(range(q), repeat=m):
            it = iter(z)
            w = find(F, [(1, 0)], lambda d, it=it: next(it))
            assert w == ((1 << m) - 1 if all(z) else None)
            hits += int(w is not None)
        assert hits == (q - 1) ** m
        print("forced", m, hits, q**m)
    for m in (0, 1, 2, 8, 11, 64, 192):
        F = [(2 << i, 0) for i in range(m - 1)] + [(0, 1)] * bool(m)
        A = [(1, 0)] if m else []
        count = []

        def draw(d, count=count):
            count.append(d)
            return 1

        bits = []
        for f in (find, blocks, evaluate):
            count.clear()
            ev = f(F, A, draw)
            w = ev if f is find else ev.witness()
            assert w == (1 << m) - 1
            bits.append(sum(count))
        assert bits[-1] == parameters(m)[1]
        print("fair bits", m, bits)


def normal_orbits():
    for m in range(11):
        d, r = parameters(m)
        mul = tower(d)
        assert reduce(xor, normal(d)) == 1
        piv = {}
        for x in normal(d):
            while x and x.bit_length() in piv:
                x ^= piv[x.bit_length()]
            assert x
            piv[x.bit_length()] = x
        pts = {x for s in range(1 << r) for x in squares(point(d, r, s), d, mul)}
        assert len(pts) == d * (1 << r) and 0 not in pts
        # Both orientations of a reconvergence and a redundant parity.
        for b in (0, 1):
            F = [
                (sum(1 << j for j in (i + 1, i + 2) if j < m), b if i + 2 < m else 1)
                for i in range(m)
            ]
            A = [sum(1 << i for i in range(j, m, 2)) for j in (0, 1)]
            A.append(A[0] ^ A[1])
            words = feasible(F, A)
            terms = list(map(monomials, words))
            missed = [0] * len(words)
            for seed in range(1 << r):
                e = OrbitEvaluation(F, [(a, b) for a in A], seed)
                z = point(d, r, seed)
                powers = [1]
                for _ in range((1 << m) - 1):
                    powers.append(mul(powers[-1], z))
                for i, p in enumerate(terms):
                    assert e.out[i] == reduce(xor, (powers[j] for j in p), 0)
                    w = e.witness(i)
                    if w is not None:
                        assert any(w == x for x, E in words[i])
                    else:
                        missed[i] += bool(p)
            assert max(missed) <= ((1 << m) - 1) // d
        print("orbits", m, d, r, len(pts), flush=True)


def sharp():
    # Assemble the binary annihilator from the first w complete root orbits.
    m = 8
    d, r = parameters(m)
    w = ((1 << m) - 1) // d
    mul = tower(d)
    P = [1]
    for s in range(w):
        for a in squares(point(d, r, s), d, mul):
            P = [q ^ mul(a, p) for q, p in zip([0] + P, P + [0])]
    assert set(P) == {0, 1} and len(P) == d * w + 1
    masks = [i for i, h in enumerate(P) if h]

    def test(x):
        return sum((x & i) == i for i in masks) % 2

    assert any(test(x) for x in range(1 << m))
    hits = 0
    for s in range(1 << r):
        ev = OrbitEvaluation([(0, 1)] * m, [(1 << i, 0) for i in range(m)], s)
        v = reduce(xor, (a for x, a in enumerate(ev.out) if test(x)), 0)
        assert bool(v) == (s >= w)
        if not v:
            continue
        hits += 1
        ts = list(squares(point(d, r, s), m, mul))

        def response(ts=ts):
            M = [1]
            for z in ts:
                M.extend([mul(a, z) for a in M])
            return reduce(xor, (M[i] for i in masks), 0)

        assert response() == v
        for i in reversed(range(m)):
            ts[i] = 0
            if not response():
                ts[i] = 1
                assert response()
        assert test(sum(t << i for i, t in enumerate(ts)))
    print("annihilator", m, d, r, d * w, len(masks), hits, 1 << r)
    assert (d, r, w, hits) == (32, 5, 7, 25)


if __name__ == "__main__":
    simple()
    normal_orbits()
    sharp()
    a = census(3, tuple(product(range(8), repeat=2)))
    b = census(4, [(5, 10, 15)])
    assert [x + y for x, y in zip(a, b)] == [24576, 12727, 916352]
