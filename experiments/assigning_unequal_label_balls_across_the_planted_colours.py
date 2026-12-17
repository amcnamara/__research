"""Moving a measured affine label across three different colour tests.

The print, zero completion and five actual measurements are from 9e251eeeb.
The tested signed marginal uses the first nine of the 26 new coin bits and
two latent bits. Each partial Walsh transform retains all shift amplitudes.
"""
from fractions import Fraction as Q
from random import Random

import numpy as np

from first_local_derivative_on_a_planted_address import source

blocks = ((0, 1), (2, 3, 4), (5, 6, 7, 8))
latent = (9, 10)
words = np.arange(1 << 11)
bits = np.array([(words >> j) & 1 for j in range(11)])
parity = np.array([x.bit_count() & 1 for x in range(len(words))])


def pack(ids):
    return np.array([sum((a >> i & 1) << b for i, b in enumerate(ids))
                     for a in range(1 << len(ids))])


def phases():
    shores = (blocks[0]+latent, blocks[1], blocks[2])
    edges = [(a, b) for u, A in enumerate(shores)
             for B in shores[u+1:] for a in A for b in B]
    state = np.zeros_like(words)
    current = [state]
    rng = Random(288384)
    rng.shuffle(edges)
    for i, (a, b) in enumerate(edges):
        state = state ^ (bits[a]*bits[b])
        if i % 3 == 0:
            current.append(state ^ parity[words & rng.randrange(len(words))])
    current.append(state)
    return np.stack(current)


def labels(q, T):
    return sum((q ^ q[words ^ (1 << j)]) << k for k, j in enumerate(T))


def rank(v):
    n = len(np.unique(v))
    assert n > 0 and not (n & (n-1))
    return n.bit_length()-1


def pieces(g, T):
    # Each response includes the character on T. The common denominator
    # is 2^|T|. These operations cannot use a hidden witness.
    m = pack(T)
    v = g[words ^ m[:, None]]
    h = 1-2*parity[np.bitwise_and.outer(m, m)]
    f = h @ v
    assert np.array_equal(f.sum(axis=0), len(m)*g)
    assert int(np.sum(f*f)) == len(m)**2*int(g @ g)
    return [(a, row) for a, row in enumerate(f) if row.any()]


def net(idx, d):
    # Tiny two-scale analog. Count every enlarged neighborhood.
    small = {i for i in idx if sum(d[i, j] <= 1 for j in idx) <= 3}
    if max(d.values()) <= 2:
        small = set(idx)
    out = {}
    for r in [1, 0]:
        for i in idx:
            if (i in small) == (r == 0) and all(
                    d[i, a] > r for a, s in out.items() if s == r):
                out[i] = r
    assert all(any(d[i, a] <= r for a, r in out.items()) for i in idx)
    return out


def split(g, T, score_labels):
    idx = sorted(g)
    d = {(i, j): rank(score_labels[i] ^ score_labels[j]) for i in idx for j in idx}
    centers = net(idx, d)
    rows = {i: pieces(g[i], T) for i in idx}
    near = {i: [a for a, r in centers.items() if d[i, a] <= 2*r+1] for i in idx}
    accept, dropped = {}, {}
    for a, r in centers.items():
        accept[a] = np.zeros(1 << len(T), dtype=bool)
        dropped[a] = accept[a].copy()
        for i in idx:
            if d[i, a] > r:
                continue
            v = score_labels[i] ^ score_labels[a]
            dropped[a][v] = True
            for shift, _ in rows[i]:
                accept[a][v ^ shift] = True
    out = {a: {} for a in centers}
    tested, missed, spill = 0, 0, 0
    for i in idx:
        for shift, term in rows[i]:
            y = score_labels[i] ^ shift
            tested += 1
            left = np.ones_like(words, dtype=bool)
            wrong = left.copy()
            for a in near[i]:
                hits = accept[a][y ^ score_labels[a]]
                wrong &= ~dropped[a][y ^ score_labels[a]]
                add = term*(left & hits)
                if add.any():
                    out[a][i] = out[a].get(i, 0)+add
                left &= ~hits
            assert not left.any()
            missed += int(np.any(wrong & (term != 0)))
            for a in centers:
                if a not in near[i]:
                    seen = int(np.count_nonzero(accept[a][y ^ score_labels[a]]))
                    assert seen*(1 << d[i, a]) <= len(words)*int(accept[a].sum())
                    spill += seen
        restored = sum(branch.get(i, 0) for branch in out.values())
        assert np.array_equal(restored, g[i]*(1 << len(T)))
    children = [{i: v for i, v in h.items() if v.any()} for h in out.values()]
    return [h for h in children if h], tested, missed, spill, set(centers.values())


def norm(branch, signs):
    f = sum(g*signs[i] for i, g in branch.items())
    return int(f @ f)


def run():
    *_, law = source()
    assert all(sum(law[e::4]) == 16 for e in range(4))
    q = phases()
    signs = 1-2*q
    current = [{i: (-1)**(i.bit_count())*np.ones_like(words) for i in range(len(q))}]
    den = len(words)
    print("phases, starting energy", len(q), Q(norm(current[0], signs), den))
    total_missed, total_spill, sizes = 0, 0, set()
    for T in blocks:
        obs = [labels(f, T) for f in q]
        groups = [split(h, T, obs) for h in current]
        current = [out for entry in groups for out in entry[0]]
        tested, lost, spill = (sum(entry[j] for entry in groups) for j in range(1, 4))
        den *= 4**len(T)
        sizes.update(*(h[4] for h in groups))
        total_missed += lost
        total_spill += spill
        print("width, branches, components, missed shifts, remote hits, energy",
              len(T), len(current), tested, lost, spill,
              Q(sum(norm(h, signs) for h in current), den))
    assert total_missed > 0 and total_spill > 0 and sizes == {0, 1}


if __name__ == "__main__":
    run()
