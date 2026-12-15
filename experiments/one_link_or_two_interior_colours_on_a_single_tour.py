"""Which one extra name suffices on a conditioned ternary arc?

The solver sees the actual clauses, the fixed signed readings and the
candidate. Generation indices are used separately to audit the proof costs.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from itertools import combinations_with_replacement as powers

import numpy as np
from choosing_a_square_line_by_successive_ternary_probes import (
    close,
    dimensions,
    f,
    force,
    independent,
    literal_score,
)
from choosing_two_ternary_arcs_before_any_greedy_line_order import prepare
from closing_the_ternary_series_with_the_original_square_names import single
from separating_two_arcs_by_a_centred_ternary_change import (
    Random,
    cover,
    neg,
    printed_rows,
    transformed,
    trivial,
)
from ternary_cubic_closure_after_the_signed_choice_totals import (
    Closure,
    both,
    coordinates,
    get,
    packedadd,
    reduce_affine,
    requested_index,
)

FIRST = [
    22,
    13,
    4,
    1,
    6,
    11,
    24,
    21,
    10,
    17,
    12,
    7,
    14,
    19,
    25,
    5,
    18,
    23,
    20,
    15,
    0,
    3,
    2,
    9,
    8,
    16,
]
BASE = [8, 11, 14, 17, 20, 1, 12, 15, 10, 13, 18, 21, 0, 3, 16, 19, 4, 7, 2, 5, 6, 9]
MOVE = (2, 16, 21)
GOOD = {(i, 9) for i in range(9)} | {(9, 10), (1, 5), (2, 5), (5, 10)}


def key(e, c):
    return 9 * e + 3 * ((c + 2 * (e % 2)) % 3) + 1


def pairs(A):
    return [b for i in range(0, len(A), 2) for b in (A[i : i + 2], (i, i + 1))]


def tour(P):
    sites = defaultdict(list)
    for i, p in enumerate(P):
        for j in p:
            sites[j].append(i)
    walk = []
    here = 0
    a = P[0][0]
    while not walk or here:
        walk.append(here)
        here = sum(sites[a]) - here
        a = sum(P[here]) - a
    assert sorted(walk) == list(range(len(P)))
    return walk


def linear(A, e=None):
    I = np.eye(len(A) + 1, dtype=int)
    R = [I[A[0]]]
    H = []
    for u, v in zip(A[::2], A[1::2]):
        i = len(H)
        R.append(I[u] + I[v] - I[i] - I[i + 1])
        H.extend([I[u] - I[v], I[i] - I[i + 1]])
    if e is not None:
        R.append(I[e] - I[-1])
    F = reduce_affine(np.array(R))
    return I @ F % 3, np.array(H) @ F % 3


@lru_cache(None)
def solutions(A, e=None):
    """Enumerate the two constant-size controls by line selections."""

    X, H = linear(A, e)
    ans = set()

    def go(H, Y):
        if len(H) == 0:
            for s in product(range(3), repeat=Y.shape[1] - 1):
                ans.add(tuple((Y @ np.array(s + (1,)) % 3).tolist()))
            return
        for r in H[:2]:
            c = np.flatnonzero(r[:-1])
            if not len(c):
                if not r[-1]:
                    go(H[2:], Y)
                    break
                continue
            j = c[0]
            m = r * r[j]
            go(
                np.delete((H[2:] - np.outer(H[2:, j], m)) % 3, j, axis=1),
                np.delete((Y - np.outer(Y[:, j], m)) % 3, j, axis=1),
            )

    go(H, X[:-1])
    return sorted(ans)


def multi(H, ids):
    n = H.shape[1] - 1
    r = n + len(ids)
    J = np.eye(r + 1, dtype=int)
    X = H @ J[list(range(n)) + [-1]]
    R = [(a, b, 0) for a, b in zip(X[::2], X[1::2])]
    for j, i in enumerate(ids):
        D = J[n + j]
        p, q = X[2 * i : 2 * i + 2]
        R.extend(
            (a, a, 1)
            for a in (D + J[-1] - p, D + J[-1] + p, D - J[-1] - q, D - J[-1] + q)
        )
    return 1 in Closure(r, 3, R, True).tab


def extension(H, polys):
    """polys are linear combinations of quadratic products in the old coordinates."""
    m = H.shape[1] - 1
    n = m + len(polys)
    T = [t for d in range(4) for t in powers(range(n), d)]
    N = (n + 1) * (n + 2) // 2
    index = {t: i for i, t in enumerate(T)}
    M = [[1 << index[tuple(sorted(t + (i,)))] for i in range(n)] for t in T[:N]]
    todo = []
    B = {}

    def add(a, b):
        while a | b:
            i = max(a.bit_length(), b.bit_length()) - 1
            if b >> i:
                a, b = b, a
            if i not in B:
                B[i] = (a, b)
                if i < N:
                    todo.append((a, b))
                return
            a, b = packedadd((a, b), B[i][::-1])

    def import_row(P, i=None):
        Q = np.zeros((m + 1, m + 1), int)
        for c, u, v in P:
            Q += int(c) * np.outer(u, v)
        Q = (Q + Q.T - np.diag(Q.diagonal())) % 3
        z = [0, 0, 0]
        if i is not None:
            z[2] = 1 << index[(m + i,)]
        for u, v in zip(*np.nonzero(np.triu(Q))):
            z[Q[u, v]] |= 1 << index[tuple(j for j in (u, v) if j < m)]
        add(z[1], z[2])

    for p, q in zip(H[::2], H[1::2]):
        import_row([(1, p, q)])
    for i, Q in enumerate(polys):
        import_row(Q, i)
    for i in range(n):
        add(1 << index[(i, i, i)], 1 << index[(i,)])
    for a, b in todo:
        v = [0] * n
        w = [0] * n
        for z, t in ((a, v), (b, w)):
            while z:
                i = (z & -z).bit_length() - 1
                z ^= 1 << i
                for j, d in enumerate(M[i]):
                    t[j] |= d
        for u, y in zip(v, w):
            add(u, y)
        if 0 in B:
            return True
    return 0 in B


def one_option(H, x):
    """Check a square name z by three factored equations at the same cap."""
    r = H.shape[1]
    J = np.eye(r + 1, dtype=int)
    E = J[list(range(r - 1)) + [-1]]
    V = H @ E % 3
    R = [(a, b, 0) for a, b in zip(V[::2], V[1::2])]
    v, z = x @ E % 3, J[r - 1]
    R.extend([(v - z, v + z, 0), (z, z - J[-1], 0), (v, z - J[-1], 0)])
    return 1 in Closure(r, 3, R, True).tab


def shapes(X, H):
    """One general homogeneous quadratic up to scalar and the old pq=0."""
    for i, (p, q) in enumerate(zip(H[::2], H[1::2])):
        h = -(X[2 * i] + X[2 * i + 1])
        terms = ((p, p), (q, q), (h, p), (h, q), (h, h))
        hits = []
        for t in product(range(3), repeat=5):
            if next((c for c in t if c), 0) != 1:
                continue
            if extension(H, [[(c, a, b) for c, (a, b) in zip(t, terms)]]):
                hits.append(t)
        assert len(hits) == [0, 0, 0, 1, 0, 27, 1, 27, 0, 27, 0][i]
        assert (1, 2, 0, 0, 0) not in hits
        yield len(hits)


def original():
    for A in (BASE, FIRST):
        assert trivial(A)
        E = [tuple(sorted((i // 2, a // 2))) for i, a in enumerate(A)]
        assert len(set(E)) == len(A) and all(i != j for i, j in E)
        tour(pairs(A))
    assert len({x // 2 for a in MOVE for x in (a, BASE.index(a))}) == 6
    W = solutions(tuple(FIRST), 23)
    assert len(W) == 92 and len({(w[10], w[11]) for w in W}) == 9
    assert {w[13] for w in W if w[5] == 1} == {0, 2}
    W = solutions(tuple(BASE))
    assert len(W) == 215
    assert [sum((w[2], w[16], w[21]) == (1, 1, c) for w in W) for c in range(3)] == [
        0,
        5,
        5,
    ]
    X, H = linear(BASE)
    F = reduce_affine(np.array([X[2] - X[-1], X[16] - X[-1], X[21]]))
    X, H = X @ F % 3, H @ F % 3
    assert H.shape == (22, 9)
    assert dimensions(close(H, [], 3), 8, 3) == (58, 34)
    assert close(H, [], 4) is None
    dead = [i for i in range(22) if close(H, [i], 3) is None]
    assert dead == [0, 3, 4, 5, 9, 10, 14, 17, 18, 19]
    for i in range(11):
        assert not single(H, i)
    for i, j in combinations(range(11), 2):
        assert multi(H, [i, j]) == ((i, j) in GOOD)
    edges = [i for i, x in enumerate(X[:-1]) if extension(H, [[(1, x, x)]])]
    assert edges == [12, 18, 19]
    assert [i for i, x in enumerate(X[:-1]) if one_option(H, x)] == edges
    # Independent packed calculation using only the two defining equations.
    for i, j in sorted(GOOD):
        assert extension(
            H,
            [
                [(1, H[2 * t + 1], H[2 * t + 1]), (-1, H[2 * t], H[2 * t])]
                for t in (i, j)
            ],
        )
    print(
        "projective quadratics",
        list(shapes(X, H)),
        "links",
        edges,
        "dead children",
        dead,
    )


def windows(B):
    """Remove links whose entire affine chart is constant after the queries."""
    R = B.ports + [-1]
    F = reduce_affine(
        np.array([[f.value(r, f.L(i + 1)) for i in R] for r in B.U + [B.fix]])
    )
    assert np.array_equal(B.V @ F % 3, B.H)
    X = dict(zip(B.ports, F[:-1]))
    meet = defaultdict(set)
    for i, (_, P, _) in enumerate(B.D):
        for e in P:
            if X[e][:-1].any():
                meet[e].add(i)
    done = set()
    for i in range(len(B.D)):
        if i in done:
            continue
        I = [i]
        done.add(i)
        for t in I:
            for e in B.D[t][1]:
                for j in meet[e] - done:
                    I.append(j)
                    done.add(j)
        if len(I) != 11:
            continue
        E = sorted({e for t in I for e in B.D[t][1]})
        H = B.H[[p for t in I for p in (2 * t, 2 * t + 1)]]
        # Keep the joint span of link readings and differences.
        J = independent(np.vstack([H] + [X[e] for e in E])[:, :-1]) + [-1]
        yield H[:, J], {e: X[e][J] for e in E}


def price(H, links):
    P = close(H, [], 3)
    assert H.shape == (22, 9) and P and dimensions(P, 8, 3) == (58, 34)
    assert close(H, [], 4) is None
    one = sum(single(H, i) for i in range(11))
    two = sum(multi(H, ij) for ij in combinations(range(11), 2))
    cut = sum(
        all(close(H, [i + j], 3) is None for j in (0, 1)) for i in range(0, 22, 2)
    )
    wire = [e for e, r in links.items() if extension(H, [[(1, r, r)]])]
    assert (one, two, cut, len(wire)) == (0, 13, 2, 3)
    return wire


def line_order(P, Q):
    """Align two directed lists up to start, direction and whole-cell pairing."""
    old = tour(P)
    new = tour(Q)
    for run in (new, new[::-1]):
        for i in range(len(old)):
            bij = dict(zip(old, run[i:] + run[:i]))
            if all(bij[r] ^ 1 == bij[r ^ 1] for r in range(len(P))):
                yield bij


def verified(B, W):
    if not W:
        return False
    C = B.C
    for key in (B.key,) + B.extra:
        C = force(C, key)
    M = max(abs(x) for row in C for x in row)
    full = {i: W.get(i, 0) for i in range(1, M + 1)}
    return not literal_score(C, full) and all(
        W[abs(x)] == int(x > 0) for x in (B.key,) + B.extra
    )


def witness(B):
    """Try two periodic line patterns. The calling chart supplies all values."""
    k = len(B.D) // 11
    Q = [port for _, P, _ in B.D for port in (P[:2], P[2:])]
    for bij in line_order(pairs(cover(BASE, MOVE, k)), Q):
        for b in (1, 2):
            w = next(
                w for w in solutions(tuple(BASE)) if w[2] == w[16] == 1 and w[21] == b
            )
            chosen = [
                bij[2 * i + int(w[BASE[2 * (i % 11)]] != w[BASE[2 * (i % 11) + 1]])]
                for i in range(11 * k)
            ]
            W = B.word(chosen)
            if verified(B, W):
                return W


def read(C, prefix, key):
    """Promise reader. A refusal to lift never gives a negative answer."""
    B = prepare(C, key, prefix)
    if B is False:
        return False, []
    probes = 0
    for H, links in windows(B):
        if close(H, [], 3) is None:
            return False, []
        for e, r in links.items():
            if not r[:-1].any():
                continue
            probes += 1
            if extension(H, [[(1, r, r)]]):
                return False, [e, probes]
    return witness(B), []


def growing(k, seed):
    A = cover(BASE, MOVE, k)
    tour(pairs(A))
    T = neg(A)
    C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
    prefix = [K[key(22 * t + e, 1)] for t in sorted({0, 1 % k}) for e in MOVE[:2]]
    keys = [K[key(21, b)] for b in range(3)]
    report = []
    for b, pin in enumerate(keys):
        W, L = read(C, prefix, pin)
        if not b:
            assert W is False and L
            report = L
            if k in (1, 4):
                B = prepare(C, pin, prefix)
                local = [price(H, X) for H, X in windows(B)]
                assert len(local) == 1 and L[0] in local[0]
        else:
            assert W
    print("signed", len(C), seed, prefix, keys, report, flush=True)


def multiple_cubes(C, M, pins):
    """Disjoint fixed link groups. Check the alternating difference over Z."""
    requested = {requested_index(M, x) for x in pins}
    fixed = {M.triples[t][2] for t in requested}
    assert len(fixed) == len(pins)
    live = requested | {i for i, (_, _, e) in enumerate(M.triples) if e not in fixed}
    D = C
    for x in pins:
        D = force(D, x)
    owner = {}
    rare = set()
    for (core, (r, _)), (_, _, e) in zip(zip(M.source.cores, M.local), M.triples):
        rare.add(core.sites[r.bit_length() - 1])
        owner.update(dict.fromkeys(core.sites, e))
    removed = {}
    for row in M.source.outside:
        group = frozenset(map(abs, row))
        cols = {owner[v] for v in group}
        if group <= rare:
            assert len(cols) == 3 and len(cols & fixed) <= 1
        elif cols.isdisjoint(fixed):
            assert len(cols) == 1
            removed[group] = next(iter(cols))
    assert len(removed) == 4 * (M.q - len(pins))
    masks = {
        i: removed[s]
        for i, r in enumerate(D)
        if (s := frozenset(map(abs, r))) in removed
    }
    assert len(masks) == len(removed)
    for i, g in masks.items():
        W = M.old_word([t for t in live if M.triples[t][2] != g], pay=False)
        P = {v: b * 255 for v, b in W.items()}
        P.update({len(W) + j + 1: 0 for j in range(2 * len(pins))})
        P.update(zip(map(abs, D[i]), (170, 204, 240)))
        for j, row in enumerate(D):
            bad = 255
            for t in row:
                bad &= P[abs(t)] ^ (255 if t > 0 else 0)
            if j not in masks:
                assert not bad
            assert abs((bad & 105).bit_count() - (bad & 150).bit_count()) == (i == j)
    return len(masks)


def small(A, seed, keys):
    C, K, M, _, s, E, _, _, N = get(neg(A), (keys[0] - 1) // 3, seed)
    pins = [K[i] for i in keys]
    T = prepare(C, pins[-1], pins[:-1])
    P = close(T.H, [], 3)
    dims = dimensions(P, T.H.shape[1] - 1, 3)
    assert dims == ((22, 20) if A == FIRST else (58, 34))
    assert sum(single(T.H, i) for i in range(len(A) // 2)) == (9 if A == FIRST else 0)
    R, Y, ends = coordinates(s, E, None)
    RA = []
    RN = []
    for a in pins:
        t = requested_index(M, a)
        e, x = next(
            (e, x) for e, (_, _, G) in enumerate(E) for (x, _), j in G.items() if j == t
        )
        RA.append(ends[e][0] - x * np.eye(R.shape[1], dtype=int)[-1])
        RN.append(N[t] - N[-1])
    F = reduce_affine(np.vstack([R] + RA))
    N = N @ reduce_affine(np.array(RN)) % 3
    native = Closure(N.shape[1] - 1, 2, both(M.triples, N))
    slopes = Closure(F.shape[1] - 1, 3, [(v, v, 1) for v in Y @ F % 3], True)
    assert 1 not in native.tab and 1 in slopes.tab
    cubes = multiple_cubes(C, M, pins)
    print(
        "cost",
        len(C),
        pins,
        dims,
        native.summary(),
        slopes.summary(),
        cubes,
        flush=True,
    )
    if A == FIRST:
        for j in (121, 124):
            B = prepare(C, K[j], pins[:2])
            assert verified(B, B.search(3, []))


if __name__ == "__main__":
    assert __debug__
    original()
    for sign in (37, 38):
        small(BASE, sign, [22, 148, 196])
        small(FIRST, sign, [208, 46, 118])
        for size in (1, 2, 3, 4, 11):
            growing(size, sign)
