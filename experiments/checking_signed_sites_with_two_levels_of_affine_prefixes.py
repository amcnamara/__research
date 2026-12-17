"""Signed early clauses and raw prefixes for two simultaneous reprints.

This checks an explicit substitution on the unsatisfiable restrictions.
It does not materialize the high and low suffix of the outer printer.
"""

from itertools import product
from random import Random

import choosing_one_masked_site_on_the_genuine_power_address as gm
import paying_for_one_direction_of_a_planted_clause_test as paid
from checking_the_old_clauses_under_every_proposed_power_address import (
    PAIRS,
    SYN,
    N,
    base,
    check,
    combine,
    early,
    graph,
    late,
)

W = 160
RAW = 25
BLOCKS = 2


def original():
    G, banned = base(graph(8))
    bits = [0, 1, 1, 1]
    clauses = [c for c in product((1, -1), (2, -2), (3, -3)) if c != (-1, -2, -3)]
    groups = []
    alias = {}
    for _ in range(BLOCKS):
        a = len(bits)
        bits.append(1)
        runs = []
        ids = [len(bits) + i * (W + 1) for i in range(N)]
        for i in range(N + 1):
            if i < N:
                x = ids[i]
                assert x == len(bits)
                bits.append(int(i % 3 == 0))
                for w in (1, -1):
                    clauses.append((-a, x if bits[x] else -x, w))
                if i % 3 == 2:
                    alias[x] = len(clauses)
                    clauses.append((x - 2 * (W + 1), x - (W + 1), x))
            run = range(len(bits), len(bits) + W)
            runs.append(run)
            bits.extend([0] * W)
            for f in run:
                for w in (1, -1):
                    clauses.append((-a, -f, w))
                alias[f] = len(clauses)
                clauses.append((f, a, 1))
        groups.append((a, ids, runs))
        for c in G:
            if len(c) == 2:
                for pad in (a,) if c == banned else (a, -a):
                    clauses.append((-ids[-c[0] - 1], -ids[-c[1] - 1], pad))
    return bits, clauses, groups, alias, G


def tail(n, F, P):
    clauses = list(F)

    def enforce(a, b, c, test):
        for u, v, w in product(range(2), repeat=3):
            if not test(u, v, w):
                clauses.append(((-1) ** u * a, (-1) ** v * b, (-1) ** w * c))

    for i in range(n + 1, n + 13, 3):
        enforce(i, i + 1, i + 2, lambda a, b, c: not (a or b or c))
    state = n + 13
    enforce(state, n + 1, n + 2, lambda a, b, c: a == P % 2)
    for q in (P, -1):
        for i in range(1, n + 1):
            if q >> i & 1:
                enforce(state, i, state + 1, lambda a, b, c: a ^ b == c)
            else:
                enforce(state, n + 1, state + 1, lambda a, b, c: a == c)
            state += 1
    return state, clauses


def compare():
    def signed(d, w):
        return tuple((-1) ** (w >> j & 1) * (j + 1) for j in early.ones(d))

    F = [signed(*item) for item in paid.F]
    for P in range(2 << paid.N):
        forms, rows, *_ = paid.extend(P)
        n, C = tail(paid.N, F, P)
        assert n + 1 == len(forms)
        assert sorted(tuple(sorted(c, key=abs)) for c in C) == sorted(
            signed(*c) for c in rows
        )
    print("tail reprints", 2 << paid.N)


def coordinates(n, m, alias, masked):
    if masked:
        return [
            [3 + i, 4 + n + alias[i] if i in alias else None]
            + [gm.indices(n, m, j)[i - 1] for j in range(3)]
            for i in range(n + 1)
        ]
    return [[i, n + 13 + i, 2 * n + 13 + i] for i in range(n + 1)]


def labels(run, rows, columns, pos):
    # low bits are terminal coordinates. Separate RAW bits per stream.
    h = len(rows)
    suffix = [0] * h
    out = []
    for i in reversed(run):
        direct, accum = pos[i][:-h], pos[i][-h:]
        entries = [columns[j] if j else 0 for j in direct]
        v = 0
        for a, j in enumerate(accum):
            suffix[a] ^= columns[j]
            use = rows[a] >> i & 1
            v |= use << a
            entries.append(suffix[a] * use)
        out.append(v + sum(p << (h + RAW * j) for j, p in enumerate(entries)))
    return out[::-1]


def evaluate(V, M, rows):
    # V and M indexed from one, V synthetic only.
    zs = []
    for q in rows:
        v = (q & 1) * SYN
        m = 0
        for i in early.ones(q >> 1):
            v ^= V[i + 1]
            m ^= M[i + 1]
        assert m == 0 and v in (0, SYN)
        zs.append(int(bool(v)))
    return zs


def extend(F, rows, target, V, M):
    n = len(M) - 1
    assert evaluate(V, M, rows) == target
    if len(rows) == 2:
        B = V + [0] * 12 + [(rows[0] & 1) * SYN]
        A = M + [0] * 13
        for q in rows:
            for i in range(1, n + 1):
                use = q >> i & 1
                B.append(B[-1] ^ (V[i] * use))
                A.append(A[-1] ^ (M[i] * use))
            assert not A[-1]
        return B, A

    def lit(i):
        return V[abs(i)] ^ ((i < 0) * SYN)

    r = SYN * target[0]
    B = [0] + [SYN * b for b in target] + [v ^ r for v in V[1:]]
    A = [0] * 4 + M[1:]
    for a, b, c in F:
        x, y = lit(a), lit(b)
        if not (M[abs(a)] or M[abs(b)]):
            v, m = x | y, 0
        elif x == SYN and not M[abs(a)] or a < 0 and b < 0:
            v, m = SYN, 0
        elif M[abs(b)]:
            assert min(a, b, c) > 0 and M[c]
            v, m = lit(c) ^ SYN, M[c]
        else:
            assert y == 0
            v, m = x, M[abs(a)]
        B.append(v ^ r)
        A.append(m)
    for a, q in enumerate(rows):
        v, m = SYN * target[gm.START[a]], 0
        for i in range(1, n + 1):
            if q >> i & 1:
                v ^= V[i] ^ r
                m ^= M[i]
            B.append(v)
            A.append(m)
        v ^= r * gm.parity(q >> 1)
        B.append(v)
        A.append(m)
        assert not m and v == (target[a] ^ target[gm.START[a]] ^ (q & 1)) * SYN
    return B, A


def measure(B, A, columns):
    # Parallel 32 proposals, keeping each prefix literal over the graph.
    live = 0
    ends = [0] * RAW
    for v, m, col in zip(B, A, columns, strict=True):
        if m:
            assert m.bit_count() == 1
            live ^= col
        for j in early.ones(col):
            ends[j] ^= v
    assert not live
    # Test non-overlap across different free graph variables as well.
    for j in range(RAW):
        current = 0
        for i, m in enumerate(A):
            if m and columns[i] >> j & 1:
                current ^= m
                assert current.bit_count() <= 1
        assert not current
    return ends


def desired(z):
    return sum((z >> j & 1) << (5 * j) for j in range(5))


def trial(seed, masked):
    rng = Random(seed)
    bits, F, groups, alias, G = original()
    n = len(bits) - 1
    x = sum(b << (i - 1) for i, b in enumerate(bits[1:], 1))
    rows = [rng.getrandbits(n + 1) for _ in range(3 if masked else 1)]
    if not masked:
        rows.append((2 << n) - 2)
    h = len(rows)
    if masked:
        L, C = gm.reprint(n, F, rows)
        real = gm.bake(n, F, rows, x)
    else:
        L, C = tail(n, F, rows[0])
        real = x
        y = rows[0] & 1
        real |= y << (n + 12)
        for a, q in enumerate(rows):
            for i in range(1, n + 1):
                y ^= bits[i] & (q >> i & 1)
                real |= y << (n + 12 + a * n + i)
    pos = coordinates(n, len(F), alias, masked)
    width = RAW * len(pos[1]) + h
    columns = [rng.getrandbits(RAW) for _ in range(L + 1)]
    perm, signed = late.rename(L, C, Random(seed))
    sites = (
        [(i,) for i in range(1, L + 1)]
        if masked
        else [
            (j,) + d
            for i in range(1, n + 1)
            for j in (2 * n + 12 + i, 2 * n + 13 + i)
            for d in ((), (i,))
        ]
    )
    cover = [[0] * len(sites) for _ in range(2)]
    count = 0
    for a, ids, runs in groups:
        V = [b * SYN for b in bits]
        V[a] = 0
        M = [0] * len(V)
        for j, i in enumerate(ids):
            run = runs[j]
            lab, *effects = labels([i, *run], rows, columns, pos)
            lift, rank = combine(effects)
            assert rank == width
            V[i] = 0
            M[i] = 1 << j
            for t in early.ones(lift(lab)):
                M[run[t]] = M[i]
        end = runs[-1]
        lift, rank = combine(labels(end, rows, columns, pos))
        assert rank == width
        init = evaluate(V, M, rows)
        for y in range(8 if masked else 2):
            target = [(y >> j) & 1 for j in range(h)] if masked else [y, gm.parity(x)]
            U = V.copy()
            for t in early.ones(
                lift(
                    sum(
                        (u ^ v) << j
                        for j, (u, v) in enumerate(zip(init, target, strict=True))
                    )
                )
            ):
                U[end[t]] ^= SYN
            B, A = extend(F, rows, target, U, M)
            ends = measure(B, A, columns)
            assert all(v in (0, SYN) for v in ends)
            baseline = columns[0] ^ sum(int(bool(v)) << j for j, v in enumerate(ends))
            for z in range(32):
                for t in early.ones(lift((desired(z) ^ baseline) << h)):
                    U[end[t]] ^= PAIRS[z]
            B, A = extend(F, rows, target, U, M)
            ends = measure(B, A, columns)
            for z in range(32):
                assert columns[0] ^ sum(
                    int(bool(v & PAIRS[z])) << j for j, v in enumerate(ends)
                ) == desired(z)
            for l, site in enumerate(sites):
                b, d = 0, 0
                for i in site:
                    b ^= B[i]
                    d ^= A[i]
                if not d:
                    cover[1][l] |= b
                    cover[0][l] |= SYN ^ b
            for i in early.ones(real):
                B[i + 1] |= 3
            # The redundant majority implication for the first two positive
            # inputs is a weakening of their negative pair.
            weak = [(-i, -i - 1, -i - 2) for i in range(1, N + 1, 3)] if masked else []
            assert all(c[:2] in G for c in weak)
            count = check(signed, perm, B, A, G + weak)
    assert all(v == SYN for row in cover for v in row)
    print(
        seed,
        "masked" if masked else "tail",
        n,
        L,
        len(signed),
        width,
        count,
        len(sites),
        "two values at 32 addresses",
    )


if __name__ == "__main__":
    compare()
    for seed in (37, 38):
        for masked in (False, True):
            trial(seed, masked)
