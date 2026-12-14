"""Actual sparse matrices of the 32,600-position scaled quadratic norm table.

The writer reduces the same cycle equations in two different spanning trees.
All controls pass only systematic matrix columns and physical words.
"""
from hashlib import sha256
from itertools import combinations

import numpy as np

from deterministic_common_zeros_from_irreducible_quadratics import CheckPrint, scaled, sizes
from reading_graph_edges_on_scrambled_quadratic_norm_checks import (
    color, correspondence, observe, systematic, width)


EXPECTED = {
    (12, 3): ('512e02800d68ece99ce8442f17e916d5c0743fa4a6c5326bd00601610e313b55',
              'dbe7d1db9f6e723c04444997bcbeff19c836f5710d7a3e96ce1b470665c6373d'),
    (12, 5): ('81f0926e203fc4f53488cce5d99700c47b362b9ed9803f675658029ad9253a7d',
              'ab479665bde6436bd9b71936070c28dc834ae680062db448a48f7372d36b3dde'),
    (15, 3): ('1422d503a7fc7aabaad5626d9cd65acd84d074f886666c7d7c85c7789bec33eb',
              '4e349715061f81fba209681d1f11a48ffed68f6f2b1e015d59158d33ac2e93a5'),
    (15, 5): ('ece13a72345dff62d509e315aa5d1e95c8f09f0938388f1d472c07cb4acbd2b0',
              'a1f158dc5bd3ebed66bb8a4db3ef19625862d7ccc7851f98aef29efaa882f727'),
    (17, 3): ('3f052030694e6ef122e2650213053b469cf0fa9e62fdee4960122ea66203846d',
              '021edcef1a95dca1c21686805c29396e7f277bb69c51d2bd7c961968f0a3207d'),
    (17, 5): ('f96b3dad35682550f97d31fd7177781ea7c2dd399b8cc9e2ae63b097167e81fc',
              '8f4bdd4f9846e7bf512651dddfc647b97a60222a35ebadbd4a758382cb063aa4'),
}


def source(n):
    edges = [(i, j) for i, j in combinations(range(n), 2)
             if n != 17 or i < 12 or (j-i) in (1, 4)]
    index = {e: i for i, e in enumerate(edges)}
    equations = []
    for i, j in edges:
        if i:
            row = [0]*len(edges)
            row[index[0, i]] = row[index[i, j]] = 1
            row[index[0, j]] = -1
            equations.append(row)
    return edges, equations


def pieces(block):
    # Systematize the constant and table on tail columns. Add a zero-sum
    # reserve correction to clear all reserve pivots.
    v = block.predict.copy()
    r, q = block.cut, block.q
    v[:, r-1] = v[:, :r].sum(axis=1) % q
    v[:, :r-1] = 0
    alpha = block.inverse[:, 0].copy()
    skip = int(np.flatnonzero(alpha)[0])
    full = v[skip] * pow(int(alpha[skip]), -1, q) % q
    # On an edge outside the tree lose one pivot and its old dimension.
    u = (v-alpha[:, None]*full) % q
    assert not u[skip].any() and block.old(full) == 1
    for row, val in zip(v, alpha):
        assert not block.residual(row).any() and block.old(row) == val
    for row in u:
        assert not block.residual(row).any() and block.old(row) == 0
    return v, alpha, u, skip, full


def printed(q, G, n, perm, labels, *, expected=EXPECTED):
    edges, equations = source(n)
    h = CheckPrint(q, G, len(edges), equations)
    by_cut = {block.cut: pieces(block) for block in (h.lower, h.upper)}
    m = h.B
    N = len(perm)
    rng = np.random.default_rng(329+q)
    s = rng.choice([-1, 1], N)
    dest = np.argsort(perm)
    delta = [labels[j]-labels[i] for i, j in edges]
    old = [a % q for a in delta]
    w = h.lift(old)
    for i, block in enumerate(h.local):
        # Mix in one arbitrary local word while keeping the other side
        # constant and nonzero. Use fresh random zero-sum corrections.
        if old[i] == 0 or ((i % 2 == 0) == (q == 3) and delta[i] % (8-q)):
            word = w[i*m:(i+1)*m]
            word += rng.integers(q, size=len(G)) @ G
            extra = rng.integers(q, size=block.cut-1)
            word[:block.cut-1] += extra
            word[block.cut-1] -= extra.sum()
    assert h.decode(w) == old
    answer = (s*w[perm] % q).astype(np.uint8)
    free = []
    center = 0 if q == 3 else 1
    for i, block in enumerate(h.local):
        for j in range(block.cut-1):
            free.append((i, j, -1))
        skip = by_cut[block.cut][3]
        for k, j in enumerate(block.columns):
            if center in edges[i] or k != skip:
                free.append((i, j, k))
    rng.shuffle(free)
    digest = sha256()

    def columns():
        for i, j, k in free:
            p = int(dest[i*m+j])
            if k == -1:
                positions = np.array([i*m+j, i*m+h.local[i].cut-1])
                entries = np.array([1, -1])
            else:
                t, alpha, u, _, _ = by_cut[h.local[i].cut]
                blocks = {i: t[k] if center in edges[i] else u[k]}
                if center in edges[i] and alpha[k]:
                    v = sum(edges[i])-center
                    value = (1 if v > center else -1)*int(alpha[k])
                    for b, (a, z) in enumerate(edges):
                        if b != i and v in (a, z):
                            full = by_cut[h.local[b].cut][4]
                            blocks[b] = ((z == v)-(a == v))*value*full % q
                entries = np.concatenate(list(blocks.values()))
                positions = np.concatenate([np.arange(b*m, b*m+m) for b in blocks])
                nz = entries != 0
                positions = positions[nz]
                entries = entries[nz]
            ids = dest[positions]
            order = np.argsort(ids)
            js = ids[order].astype(np.int32)
            xs = (entries[order]*s[js]*s[p] % q).astype(np.uint8)
            digest.update(np.array([p, len(js)], dtype="<i4").tobytes())
            digest.update(js.astype("<i4", copy=False).tobytes())
            digest.update(xs.tobytes())
            yield p, js, xs
        pair = digest.hexdigest(), sha256(answer).hexdigest()
        assert pair == expected[n, q]
        print(q, "matrix", pair[0], "word", pair[1])
    return columns(), answer


def check(n, G):
    labels = list(range(n)) if n < 16 else list(range(12))+[12, 13, 12, 13, 14]
    size = len(G[0])*len(source(n)[0])
    perm = np.random.default_rng(317).permutation(size)
    print("vertices", n, "physical", size)
    both, words = [], []
    for q in (3, 5):
        columns, word = printed(q, G, n, perm, labels)
        a = observe(q, columns, word, scaled=True)
        both.append(a)
        words.append(word)
        print(q, "long", a.long, "sizes", a.class_sizes, "terms", a.terms, "rays", len(a.names))
    assert np.all((words[0] != 0) | (words[1] != 0))
    alignment, counts = correspondence(*both)
    E, joint, colors, edges = color(*both, alignment)
    print("intersections", min(counts), max(counts), "colors", colors, edges)
    assert len(E) == len(alignment) and len(set(joint)) == min(15, n)
    assert len(colors) == n-12
    if n < 16:
        assert len(edges) == (n-12)*(n-13)//2
    else:
        assert all(sum(v in edge for edge in edges) == 2 for v in colors)
    assert all(colors[u] != colors[v] for u, v in edges) and len(set(colors.values())) <= 3
    bad = list(alignment)
    bad[0], bad[1] = bad[1], bad[0]
    try:
        color(*both, bad)
    except ValueError as ex:
        print("wrong edge", ex)
        assert str(ex) == "inconsistent triangles"
    else:
        raise AssertionError("wrong alignment passed")
    if n == 15:
        # A graph automorphism keeps every triangle. Two paired colors
        # collide with the two unused corners of a rectangle.
        x, y = next((i, j) for i, j in combinations(range(n), 2)
                    if all(a != b for a, b in zip(joint[i], joint[j])))
        swap = {x: y, y: x}
        rev = {ends: e for e, ends in E.items()}
        shifted = [alignment[rev[tuple(sorted(swap.get(i, i) for i in E[e]))]]
                   for e in range(len(E))]
        rival = both[1].realize(shifted)
        assert rival.edges == E
        collisions = sum(joint[i][0] == joint[j][0] and rival.values[i] == rival.values[j]
                         for i, j in E.values())
        assert collisions == 2
        print("wrong vertex map", x, y, "collisions", collisions)
        try:
            color(*both, shifted)
        except ValueError as ex:
            assert "uncovered" in str(ex)
        else:
            raise AssertionError("wrong vertex map passed")


if __name__ == "__main__":
    for q in (3, 5):
        rows = ((1, 2, 0, 1, 0), (1, 0, 1, 2, 1))
        cols = list(systematic(q, rows))
        assert len(cols) == 3
        for p, js, xs in cols:
            assert all(sum(int(v)*r[j] for j, v in zip(js, xs)) % q == 0 for r in rows)
    for c in (1, 3, 11):
        for d in (66, 131, 1351):
            Q, B, N = sizes(d, c)
            assert width(N, c) == B
    G, _ = scaled()
    for n in (12, 15, 17):
        check(n, G)
