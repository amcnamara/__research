"""Check literal-only restrictions on the signed odd-power controls.

The reduced rows occur in matching pairs so each nonconstant old name
can be followed immediately by a cancelling filler. This tests the
literal hypothesis, not its probability on longer independent runs.
"""

from itertools import product
from random import Random
from unittest.mock import patch

import checking_the_old_clauses_under_every_proposed_power_address as old
from checking_the_old_clauses_under_every_proposed_power_address import (
    PAIRS,
    SYN,
    N,
    base,
    combine,
    early,
    fold,
    graph,
)


def clause_on(row, labels):
    return tuple(labels[abs(x) - 1] * (1 if x > 0 else -1) for x in row)


def exclude_except(word):
    return [
        tuple(i if bit == 0 else -i for i, bit in enumerate(bits, 1))
        for bits in product(range(2), repeat=3)
        if bits != word
    ]


def nae(row, key):
    assert len(row) == 3 or key not in map(abs, row)
    if len(row) == 2:
        row = (*row, key)
    return row, tuple(-i for i in row)


def encode(seed, paired, masked, word=(1, 0, 1)):
    assert paired
    rng = Random(seed)
    G, released = base(graph(8))
    H = exclude_except(word)
    # A single masked group in this reduced control, assigned to bit one.
    p = [1, 3, 5]
    key = p[0]
    shift = word[0] if masked else 0
    a = 7
    edges = list(range(8, 8 + 2 * N, 2))
    fillers = [i + 1 for i in p + edges]
    final = list(range(edges[-1] + 2, edges[-1] + 12))
    n = max(final)
    columns = [rng.getrandbits(25) for _ in range(n + 1)]
    for x in p + edges:
        columns[x + 1] = columns[x]

    old_rows = [clause_on(c, p) for c in H]
    linking = [(-a, x if j % 3 == 0 else -x) for j, x in enumerate(edges)]
    linking.extend((-a, -x) for x in fillers + final)
    local = [clause_on(c, edges) + ((a,) if c == released else ()) for c in G]
    if masked:
        old_rows.extend(t for c in local + linking for t in nae(c, key))
        residual = G + [tuple(-i for i in c) for c in G if len(c) == 3]
    else:
        for c in local:
            old_rows.extend([c] if len(c) == 3 else [(*c, a), (*c, -a)])
        old_rows.extend(t for c in linking for t in early.ternary(c, n))
        residual = G + [clause_on(c, range(N + 1, N + 4)) for c in H]
    V = [0] * (n + 1)
    M = V.copy()
    for i, bit in enumerate(word):
        x = p[i]
        V[x] = 3 * bit
        if masked:
            V[x] |= SYN * bit
            V[x + 1] |= SYN * (bit ^ shift)
        else:
            M[x] = M[x + 1] = 1 << (N + i)
    V[a] = (3 * (1 ^ shift)) | (SYN * shift)
    for x in fillers + final:
        V[x] |= 3 * shift
    for i, x in enumerate(edges):
        V[x] = 3 * (shift ^ int(i % 3 == 0)) | SYN * shift
        M[x] = M[x + 1] = 1 << i
    effect, rank = combine([fold(columns[x]) for x in final])
    assert rank == 5
    constant = fold(columns[0])
    for x in range(1, n + 1):
        if (V[x] & SYN) == SYN:
            constant ^= fold(columns[x])
    for z, t in enumerate(PAIRS):
        for j in early.ones(effect(z ^ constant)):
            V[final[j]] |= t
    return residual, columns, V, M, old_rows


def checks():
    # Every NAE type and every signed choice of payload.
    for (x, y, z), u in product(product(range(2), repeat=3), range(2)):
        f = (x ^ u, y ^ u, z ^ u)
        assert (len(set(f)) != 1) == (0 < x + y + z < 3)
        assert (len({x ^ u, y ^ u, u}) != 1) == (x + y > 0)
        if z == 0:
            assert (len({1 - x, 1 - y, z}) != 1) == (x * y == 0)
    G, _ = base(graph(8))
    for word in product(range(2), repeat=3):
        for masked in [False, True]:
            for seed in [37, 38]:
                residual, *_ = encode(seed, True, masked, word)
                assert all(len(set(map(abs, c))) == len(c) for c in residual)
                n = N if masked else N + 3
                with patch.object(
                    old, "encoding", lambda s, t, b=masked, w=word: encode(s, t, b, w)
                ):
                    V, M, (rows, _, val, _), rem = old.make(seed, True)
                assert val < 32 and rem == residual
                assert old.check(rows, list(range(len(V))), V, M, residual) == len(
                    residual
                )
                assert max(x.bit_count() for x in M) == 1
                assert set(M) == {0, *(1 << i for i in range(n))}
    redundant = [tuple(-x for x in c) for c in G if len(c) == 3]
    assert all(c[:2] in G for c in redundant)
    status = old.cubic(N, G + redundant)
    assert status == (2930, 3304, False)
    print("early 32", "masked cubic", status, flush=True)


if __name__ == "__main__":
    from sys import argv

    checks()
    if "--full" in argv:
        for seed, masked in [(37, False), (38, True)]:
            with patch.object(old, "encoding", lambda s, t, b=masked: encode(s, t, b)):
                print("masked" if masked else "product", end=" ", flush=True)
                old.signed(seed, True)
