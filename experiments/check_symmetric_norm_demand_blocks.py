"""Direct small matrices for the tensor escape and quadratic-norm replacement."""

from itertools import chain, combinations, product

import numpy as np
from deterministic_common_zeros_from_irreducible_quadratics import (
    CheckPrint,
    accepts,
    projective,
    scaled,
    sizes,
    trace_points,
)
from joint_cover_on_reindexed_demand_checks import basis


def triple(G, q):
    keys = {bytes((v % q).astype(np.uint8)): i for i, v in enumerate(G.T) if i >= 312}
    for i in range(312, 344):
        for a in range(1, q - 1):
            x = G[:, i, None]
            T = (-(G * a + x) * pow(-1 - a, -1, q) % q).T.astype(np.uint8)
            for j in range(312, G.shape[1]):
                k = keys.get(bytes(T[j]))
                if k is not None and len({i, j, k}) == 3:
                    assert not np.any((G[:, i] + a * G[:, j] - (a + 1) * G[:, k]) % q)
                    return i, j, k, a
    return None


def tensor():
    axes = {q: np.array([(1, i) for i in range(q)] + [(0, 1)]) for q in (3, 5)}
    G = {q: np.asarray([x[int(q == 5)] for x in product(axes[3], axes[5])]) for q in axes}
    for a, b in product(product(range(3), repeat=2), product(range(5), repeat=2)):
        assert np.any((G[3] @ a % 3 == 0) & (G[5] @ b % 5 == 0))
    for q, A in axes.items():
        W = np.array(list(product(range(q), repeat=2))) @ A.T % q
        V = A @ np.eye(q + 1, dtype=np.int64)[:2]
        C = np.array([(W + v)[np.all((W + v) % q != 0, axis=1)][0] % q for v in V])
        coord = np.arange(24) // 6 if q == 3 else np.arange(24) % 6
        lifted = C[np.ix_(coord, coord)]
        assert np.all(lifted != 0)
        vectors = []
        for e, a in product(np.eye(24, dtype=np.int64), G[q].T):
            vectors.extend([np.outer(e, a).ravel(), np.outer(a, e).ravel()])
        transpose = np.array(vectors).T
        rel = basis(q, transpose, 96)
        assert len(rel) == 4
        extended = np.column_stack((transpose, lifted.ravel()))
        assert len(basis(q, extended, 97)) == 5
        assert len(basis(q, np.column_stack((transpose, np.ones(576, dtype=int))), 97)) == 4
        print("tensor leak", q, len(vectors) - len(rel), C.tolist())


def tensions(n):
    edges = list(combinations(range(n), 2))
    d = len(edges)
    rows = []
    for u, v in combinations(range(1, n), 2):
        r = [0] * d
        r[edges.index((0, u))] = 1
        r[edges.index((u, v))] = 1
        r[edges.index((0, v))] = -1
        rows.append(r)
    return edges, rows


def shapes(G):
    for q in (3, 5):
        assert not projective(G[:, 311:], q)
        t = triple(G, q)
        assert t is not None
        print("tail check", q, t)
        for rows in ([], [(1,)]):
            p = CheckPrint(q, G, 1, rows)
            assert accepts(q, p.length, p.rows(), G)
            checks = p.rows()
            check = next(checks)
            bad = dict(check)
            pivot = p.local[0].columns[0]
            bad[pivot] = (bad.get(pivot, 0) + 1) % q
            assert np.any(G[:, pivot] % q)
            assert not accepts(q, p.length, chain([bad], checks), G)
            # Add every kind of local noise and check a one-cell defect.
            rng = np.random.default_rng(1475)
            i = p.local[0].cut - 1
            base = p.lift([int(not rows)]) + rng.integers(0, q, len(G)) @ G
            extra = rng.integers(0, q, i)
            w = base.copy()
            w[:i] += extra
            w[i] -= extra.sum()
            assert p.decode(w) == [int(not rows)]
            w[i] += 1
            try:
                p.decode(w)
            except ValueError as e:
                assert "local" in str(e)
            else:
                raise AssertionError("bad reserve sum passed")
            print("scaled matrix", q, p.length, p.rank, p.local[0].cut, flush=True)


def joins(n, G):
    edges, rows = tensions(n)
    d = len(edges)
    labels = [v % 15 for v in range(n)]
    old = np.array([(labels[v] - labels[u]) % 15 for u, v in edges])
    assert np.count_nonzero(old == 0) == int(n == 16)
    data = {}
    for q in (3, 5):
        other = 8 - q
        p = CheckPrint(q, G, d, rows)
        assert p.dimension == n - 1 and p.rank == 326 * d
        w = p.lift(old)
        assert p.decode(w) == (old % q).tolist()
        blocks = w.reshape(d, p.B)
        for i, (b, v) in enumerate(zip(p.local, old, strict=True)):
            # Alter one arm per noncolliding edge. At the only collision
            # use both arms and every reserve direction.
            if v and ((v % 3 != 0) != (q == 5)):
                continue
            assert not v or v % other
            z = np.arange(1, len(G) + 1) + i
            blocks[i] += z @ G
            h = b.cut - 1
            extra = 1 + np.arange(h) % (q - 1)
            blocks[i, :h] += extra
            blocks[i, h] -= extra.sum()
        w %= q
        assert p.decode(w) == (old % q).tolist()
        for check in p.cross():
            assert sum(int(w[j]) * a for j, a in check.items()) % q == 0
            for i in {j // p.B for j in check}:
                got = sum(a * G[:, j % p.B] for j, a in check.items() if j // p.B == i)
                assert not np.any(got % q)
        data[q] = w
    digits = (10 * data[3] + 6 * data[5]) % 15
    holes = np.count_nonzero(digits.reshape(d, p.B) == 0, axis=1)
    assert np.array_equal(holes > 0, old == 0)
    if n == 15:
        excess = digits - 1
        assert min(excess) >= 0 and max(excess) <= 13
        for q in (3, 5):
            assert p.B == 32600
            assert np.array_equal((excess + 1) % q, data[q])
    else:
        assert holes.sum() >= 384 - 40 - 312
    print("joined", n, d, p.length, p.rank, "holes", holes.sum())
    return p.rank


def production():
    for c in (1, 3, 12, 300):
        for d in (1, 105, 120, 256, 10**6):
            Q, B, N = sizes(d, c)
            assert Q >= d**c and B % 100 == 0
            assert 32 * Q * (Q - 1) - 14 * Q**2 > 16 * Q * (Q - 1)
            assert B // 100 - Q // 32 >= 3 and B // 100 + 1 < B // 30
            assert Q ** (2 * c + 1) >= N**c
        print("exponent", c, 4 * c + 2)
    assert len(trace_points(2**20)) == 2**15


if __name__ == "__main__":
    tensor()
    G, special = scaled()
    print("scaled", G.shape, len(special), flush=True)
    assert len(special) == 185
    shapes(G)
    assert joins(15, G) == 34230 and joins(16, G) == 39120
    production()
