"""Test constructive transversality and source indistinguishability under small isotropic caps."""
from itertools import combinations
from random import Random

from shortened_css_readouts import basis, graph_word, legal, linear, perp, proj, q, span, state
from symplectic_shore_compression import dimension


def on_axes(w, axes, n):
    return all(state(w, i, n) in (0, 1 + ((axes >> i) & 1)) for i in range(n))


def transverse(w, K, n):
    axes = w >> n
    swaps = 0
    while True:
        common = {h for h in K if on_axes(h, axes, n)}
        h = next((t for t in sorted(common) if t), None)
        if h is None:
            return w, axes, swaps
        i = next(i for i in range(n) if state(h, i, n))
        if state(w, i, n):
            w ^= h
        axes ^= 1 << i
        assert on_axes(w, axes, n)
        assert sum(on_axes(t, axes, n) for t in K) * 2 == len(common)
        swaps += 1


def tests():
    rng = Random(178842)
    caps = cases = swaps = one_holes = 0
    for k in range(1, 4):
        for m in range(1, 6):
            n = k+m
            for _ in range(18):
                d = rng.randrange(k+1)
                rows = [0]*n
                for i, j in combinations(range(n), 2):
                    if rng.randrange(2):
                        rows[i] |= 1 << j
                        rows[j] |= 1 << i
                readouts = []
                while len(readouts) < d:
                    a = rng.randrange(1 << n)
                    if a not in span(readouts):
                        readouts.append(a)
                selectors = perp(readouts, n)
                seed = rng.randrange(1 << n)
                U = list(range(k))
                V = list(range(k, n))
                B = []
                for x in selectors:
                    w = graph_word(rows, x ^ seed)
                    B.append((proj(w, U, n), proj(w, V, n)))
                physical = [(p, w) for p, w in B if legal(w, m)]
                available = {p for p, w in physical}
                K = {w ^ B[0][1] for p, w in B if p == B[0][0]}
                caps += 1
                for p, w in physical:
                    adj, axes, steps = transverse(w, K, m)
                    assert (p, adj) in B
                    section = [(r, v) for r, v in B if on_axes(v, axes, m)]
                    flat = {r for r, v in section}
                    assert len(flat) == len(section) and len(flat) >= 1 << (k-d)
                    assert p in flat <= available and all(not q(r, k) for r in flat)
                    assert len(basis(r ^ p for r in flat)) == dimension(flat)
                    cases += 1
                    swaps += steps
                if k == 3 and d <= 2:
                    for hole in range(64):
                        if not q(hole, k):
                            assert bool(available) == bool(available - {hole})
                            one_holes += 1
    return caps, cases, swaps, one_holes


if __name__ == '__main__':
    print('caps, full-witness flats, axis switches, one-hole tests', tests())
