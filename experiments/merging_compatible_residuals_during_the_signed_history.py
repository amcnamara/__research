"""Repair the lost live call by retaining the weaker remaining clauses.

Two independently computed views. A circuit for the actual rectangular
reader, and a variable-size replay at source level to see which prefix was
dropped. In both, clause indices are retained and duplicates are legal.
"""

from itertools import product

from solving_unknown_binary_remainders_with_one_bit_per_reply import (
    Packet,
    Program,
    Rows,
    at,
    clean,
    layout,
    lift,
    obstacle,
    pack,
    rank,
    reaches,
    sampled,
    satisfies,
    typed,
    used,
    witness,
)


def closure(P, live, M):
    n = len(live)
    arc = []
    for on, row in zip(live, M, strict=True):
        f, _, t = rank(P, row, 3)
        active = P.meet(on, -P.some(t))
        last = rank(P, row[::-1], 1)[0][::-1]
        arc.append(([P.meet(active, x) for x in f], last))
    B = range(2 * n)
    R = [
        [
            1
            if a == b
            else P.some(
                x
                for f, s in arc
                for x in [P.meet(f[a ^ 1], s[b]), P.meet(f[b], s[a ^ 1])]
            )
            for b in B
        ]
        for a in B
    ]
    for c in B:
        R = [[P.join(R[a][b], P.meet(R[a][c], R[c][b])) for b in B] for a in B]
    return R


def stronger(P, R, M, k):
    # In any full solution, do the remaining literals in c each
    # imply one of those in d? Only indices in the suffix are tested.
    n = len(M)
    B = range(2 * k, 2 * n)
    end = [P.some(row[2 * k :]) for row in M]
    E = [[-used(P, row[2 * k :], R[j][2 * k :]) for j in B] for row in M]
    return end, [[-used(P, row[2 * k :], L) for L in E] for row in M]


def cut(P, cap, M, R, k, data):
    n = len(M)
    end, imp = stronger(P, R, M, k + 1)
    A = []
    for enabled, bits, T in data:
        for b in [0, 1]:
            lit = 2 * k + b
            after = [P.meet(t, -row[lit]) for t, row in zip(T, M, strict=True)]
            bad = [-enabled, R[lit][lit ^ 1], used(P, after, [-x for x in end])]
            bad.extend(
                P.choose(v, R[2 * j + 1][lit ^ 1], R[2 * j][lit ^ 1])
                for j, v in enumerate(bits)
            )
            code = [
                P.some(P.meet(after[j], imp[j][r]) for j in range(n)) for r in range(n)
            ]
            A.append((-P.some(bad), bits + [2 * b - 1], after, code))
    weak = [[-used(P, X, [-v for v in Y]) for _, _, _, Y in A] for _, _, _, X in A]
    keep = []
    for i, (ok, *_) in enumerate(A):
        earlier = P.some(P.meet(A[j][0], weak[j][i]) for j in range(i))
        strict = P.some(
            P.meet(A[j][0], P.meet(weak[j][i], -weak[i][j]))
            for j in range(i + 1, len(A))
        )
        keep.append(P.meet(ok, -P.join(earlier, strict)))
    C = []
    for mark in rank(P, keep, min(cap, len(A))):

        def field(pos, count, mark=mark):
            return [
                P.some(P.meet(s, a[pos][i]) for a, s in zip(A, mark, strict=True))
                for i in range(count)
            ]

        C.append((P.some(mark), field(1, k + 1), field(2, n)))
    return C


def sweep(P, live, M, cap):
    R = closure(P, live, M)
    data = [(1, [], live)]
    for k in range(len(live)):
        data = cut(P, cap, M, R, k, data)
    return data[0][:2]


def schedule(t, cap=None, both=False):
    P = Program(t)
    V, F, A, M = layout(P)
    live = clean(P, A, M)
    reached, x = sweep(P, live, M, t if cap is None else cap)
    debug = [reached]
    if both:
        y, old = witness(P, A, M, t.bit_length() - 1)
        x = [P.choose(old[1], a, b) for a, b in zip(y, x, strict=True)]
        debug += old
    return P.seal(lift(P, V, F, x)), debug


def model(n, rows, cap):
    """Independent implication and dominance implementation.
    Trace records active cut, count before capping, and expected prefix.
    """
    U = [set(row) for row in rows if not any(-a in row for a in row)]
    if any(not c for c in U):
        return None, []
    I = range(len(U))
    V = [i * s for i in range(1, n + 1) for s in [-1, 1]]
    R = {x: {x} for x in V}
    for c in U:
        if 1 <= len(c) <= 2:
            x, y = min(c), max(c)
            R[-x].add(y)
            R[-y].add(x)
    for x in V:
        for y in V:
            if x in R[y]:
                R[y].update(R[x])
    active = [((), set(I))]
    trace = []
    for i in range(1, n + 1):
        S = [{k for k in c if abs(k) > i} for c in U]
        mask = [sum(1 << j for j in I if all(R[v] & S[j] for v in s)) for s in S]
        row = []
        for k, remaining in active:
            for a in (-i, i):
                if -a in R[a] or any(-a in R[b] for b in k):
                    continue
                fresh = {j for j in remaining if a not in U[j]}
                if any(not S[j] for j in fresh):
                    continue
                code = 0
                for j in fresh:
                    code |= mask[j]
                if any(z & code == z for _, _, z in row):
                    continue
                row = [z for z in row if z[2] & code != code]
                row.append((k + (a,), fresh, code))
        trace.append(len(row))
        active = [(k, z) for k, z, _ in row[:cap]]
        if not active:
            return None, trace
    x = [int(v > 0) for v in active[0][0]]
    assert satisfies(rows, x)
    return x, trace


def hidden(r):
    """The first r variables repeat in a later block."""
    rows = []
    for v in range(1, r + 1):
        a, z, y, u = v, r + v, 2 * r + v, 3 * r + v
        rows.extend([(-a, y), (a, -y)])
        rows.extend(
            (s * z, -y if v == 2 else y, b * u) for s, b in product((-1, 1), repeat=2)
        )
    return 4 * r, rows


def label_check(n, rows, x):
    N = n + len(rows) + sum(map(len, rows)) + 3
    marks = [0] * (N * N + N)
    marks[:n] = x
    for j, row in enumerate(rows):
        p = n + j * (1 + sum(map(len, rows)))
        for i, v in enumerate(row):
            marks[p + i + 1] = int(marks[p + i] or x[abs(v) - 1] == int(v > 0))
    return marks


def audit(t, cap, cases, read=False):
    P, debug = schedule(t, cap)
    bank = Packet(P, cases)
    labels, found = bank.compare(debug)
    if read:
        assert labels == bank.replay(True, Rows(P) if len(cases) <= 8 else None)
    hits = dead = 0
    for i, (n, C) in enumerate(cases):
        result, _ = model(n, C, cap)
        ori = at(labels, i)
        assert ori == label_check(n, C, result or [0] * n)
        valid = at(found, i)[0]
        assert (result is not None) == valid
        if valid:
            assert satisfies(pack(n, C)[1], ori)
        if valid:
            hits += 1
        elif not any(satisfies(C, X) for X in product((0, 1), repeat=n)):
            dead += 1
    print(
        "merge",
        t,
        cap,
        read,
        P.count,
        P.turns,
        len(cases),
        hits,
        dead,
        len(cases) - hits - dead,
        flush=True,
    )


def stranded(r):
    n, C = hidden(r)
    t = n + len(C) + sum(map(len, C)) + 3
    k = t.bit_length() - 1
    assert k < r and t == 26 * r + 3
    failed, levels = model(n, C, t)
    assert failed is None
    assert levels[k] == 1 << (k + 1)
    # After one further doubling the t retained prefixes all start with zero.
    assert k + 2 <= r and levels[k + 1] == 2 * t and (1 << (k + 1)) > t
    needed = [int(j != 1) for j in range(r)]
    sol = needed + [0] * r + needed + [0] * r
    assert satisfies(C, sol)
    H, packed = pack(n, C)
    assert H == 512 * t * t and satisfies(packed, label_check(n, C, sol))
    # Independent check of the unresolved quartet in the leftmost
    # deletion fallback. There is no cross-component implication.
    # Positions are x,z,y,u. Use constant Boolean values as gate inputs.
    for flip in [0, 1]:
        g = Program(8)
        M = [
            [int(s in row) * 2 - 1 for j in range(1, 5) for s in (-j, j)]
            for row in [[-1, 3], [1, -3], [2, 4], [2, -4], [-2, 4], [-2, -4]]
        ]
        pairs = [(rank(g, row, 1)[0], rank(g, row[::-1], 1)[0][::-1]) for row in M]
        outcome = reaches(g, pairs, 4)
        assert len(g.gates) == 0 and outcome[0] == outcome[2] == -1
        assert satisfies(
            [(-1, 3), (1, -3)]
            + [
                (s * 2, -3 if flip else 3, b * 4) for s, b in product((-1, 1), repeat=2)
            ],
            [int(z > 0) for z in outcome],
        ) == bool(flip)
    print(
        "compressed obstruction",
        r,
        t,
        k,
        levels[k],
        levels[-1],
        2,
        t * t + t + 1,
        flush=True,
    )


def main():
    import sys

    if sys.argv[1:] == ["repair"]:
        audit(34, 1, obstacle(), True)
    else:
        for t in range(3, 12):
            audit(t, t, list(typed(t)), True)
        for t in (11, 15):
            audit(t, 1, list(sampled(t, 500)))
        for r in (10, 11, 12, 18, 24):
            stranded(r)
        # Feed both searches into the same plan. On no usable deletion
        # list the second circuit still always checks a putative answer.
        P, debug = schedule(13, both=True)
        cases = list(sampled(13, 512))
        b = Packet(P, cases)
        x, H = b.compare(debug)
        assert b.replay(True) == x
        for i, (n, C) in enumerate(cases):
            works = satisfies(pack(n, C)[1], at(x, i))
            assert works == any(satisfies(C, z) for z in product(range(2), repeat=n))
        print("joint", P.count, P.turns, len(cases), H[0].bit_count(), H[2].bit_count())


if __name__ == "__main__":
    main()
