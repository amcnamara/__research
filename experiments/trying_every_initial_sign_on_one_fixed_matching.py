"""Tests on a single chronological history. No physical strip is expanded."""

from collections import Counter
from itertools import combinations, product
from math import isqrt

from choosing_a_pair_without_finding_a_propagation_witness import affine_rows, pivots
from keeping_one_solution_by_deleting_a_single_pair_pattern import (
    Model,
    Paired,
    list_up_to,
)
from keeping_the_same_signed_matching_through_the_last_pair_reply import (
    clause,
    close,
    decode,
    expand,
    holds,
    lift,
    matching,
    pairs,
    patterns,
    reader,
    run,
    start,
    state,
    template,
)
from reading_a_forced_pattern_from_the_history_alone import project


def check_lifts(S, J, W, y):
    """Verify at all three possible earlier deletions. Packed lanes are
    distinct target words. Gate outputs and every arithmetic row are recomputed."""
    side = isqrt(S.H // 2)
    M = Model(side, matching(S.H))
    A = Paired(M, 3)
    T = M.digits[M.h :]
    assert M.h == S.H and len(W) > 0 and side >= 2 * A.length
    X = [sum(w[i] << j for j, w in enumerate(W)) for i in range(S.H)]
    mask = (1 << len(W)) - 1
    for early in range(A.length):
        z = [int(i == early) for i in range(A.length)]
        w = A.whole(z, list(W[0]))
        V = {i: mask if b else 0 for i, b in w.items()}
        for i, (a, b) in enumerate(T):
            V[a], V[b] = X[i], 0

        def read(i, V=V):
            return V[i] if i > 0 else mask ^ V[-i]

        for c, a, b, xor in M.gates:
            r, s = read(a), read(b)
            V[c] = r ^ s if xor else r | s
        for row in M.cnf + A.extra:
            ok = 0
            for a in row:
                ok |= read(a)
            assert ok == mask
        for j, t in enumerate(z):
            assert V[M.digits[2 * j][0]] == t * mask and V[M.digits[2 * j + 1][0]] == 0
        assert all((V[i] & 1) == v for i, v in w.items())
    assert holds(y, [clause(*b) for b in J])
    final = A.whole([0] * A.length, list(y))
    assert final and tuple(final[a] for a, b in T) == y
    # Read every earlier binary ban as a signed complement-row trit.
    for i, j, a, b in J:
        opts = [(s, t, s + t if a == b else t + 1 - s) for s, t in pairs]
        z = a + b if a == b else b + 1 - a
        assert [(s, t) for s, t, tval in opts if tval == z] == [(a, b)]
    return len(M.cnf) + len(A.extra)


def small(on):
    catalog = [(1, 1, 1)]
    S = start(1, catalog if on else [], catalog=catalog)
    W = set()
    J0 = list(S.J)
    calls = entries = 0

    def collect(T, J, K):
        nonlocal calls, entries
        assert J == tuple(J0)
        calls += 1
        U = sorted(abs(i) - 1 for P in T.paths.values() for i in P)
        rank = {i: j for j, i in enumerate(U)}
        A = [clause(*row) for row in J]
        R = close(
            len(U),
            [
                clause(rank[i], rank[j], a, b)
                for i, j, a, b in J
                if i in rank and j in rank
            ],
        )
        for i, j in K:
            for a, b in pairs:
                B = patterns(R, 1, R[2 * rank[i] + a] | R[2 * rank[j] + b])
                assert len(B) == 1
                w = expand(T, U, B[0])
                assert w[i] == a and w[j] == b and holds(w, A)
                if entries % 19 == 0:
                    assert [w] == list_up_to(
                        T.H, A, 1, [-v for v in clause(i, j, a, b)]
                    )
                W.add(w)
                entries += 1

    rule = reader(1, catalog=catalog)

    def step(H, J):
        b = rule(H, J)
        J0.append(b)
        return b

    y, J = run(S, step, check=collect)
    assert tuple(J0) == J
    rows = check_lifts(S, J, sorted(W), y)
    print(
        "bank",
        on,
        S.H,
        len(S.J),
        calls,
        len(J),
        entries,
        len(W),
        rows,
        S.extract(y),
        flush=True,
    )


def controls():
    for b, d in [(1, 0), (2, 2)]:
        moves = thin = 0
        for mask in range(4):
            active = [r for i, r in enumerate(template(1)) if mask >> i & 1]
            S = start(1, active, bank=b, width=d)
            log = []
            y, J = run(S, reader(1, bank=b, width=d), bank=b, width=d, log=log)
            assert (y is None) == (mask == 3)
            assert list(J) == list(S.J) + [
                t[-1] for t in log if t[0] in ("ask", "thin")
            ]
            if y:
                assert holds(S.extract(y), active)
                assert log[-1][0] == "end" or log[-1][4]
            moves += sum(r[0] == "ask" for r in log)
            thin += sum(r[0] == "thin" for r in log)
        print("budget", b, d, moves, thin, flush=True)


def logical(n, F):
    rows = []
    for i, (a, b, c) in enumerate(template(n)):
        p = n + i + 1
        rows.extend(((a, b, p if (a, b, c) in F else -p), (a, c, -p)))
    return rows


def force(n, x):
    slots = template(n)
    if n == 3:
        return [c for c in slots if holds(x, [c])]
    return [
        r
        for r in slots
        if sum(t < 0 for t in r) % 2 != sum(x[abs(t) - 1] for t in r) % 2
    ]


def forced(n):
    slots = template(n)
    S0 = start(n, [])
    E = sum(len(P) * len(Q) for P, Q in combinations(S0.paths.values(), 2))
    z = len(S0.J)
    tot = raw = 0
    for x in product((0, 1), repeat=n):
        F = force(n, x)
        assert [y for y in product((0, 1), repeat=n) if holds(y, F)] == [x]
        S = start(n, F)
        assert decode(S0, slots, S.J) == F
        assert [b[:2] for b in S.J] == [b[:2] for b in S0.J]
        M = Counter()
        for e, f in zip(S0.J, S.J, strict=True):
            if e != f:
                for i in (0, 1):
                    M[e[i]] += e[i + 2] - f[i + 2]
        assert all(v == 0 for v in M.values()) and len(set(S.switched)) == len(slots)
        B = logical(n, F)
        assert not pivots(affine_rows(B))
        assert (project(B, list(combinations(range(len(S.paths)), 2))) is None) == (
            n == 4
        )
        assert len(pivots(affine_rows(F))) == n
        if n == 3 and x in ((0, 0, 0), (1, 1, 1)):
            log = []
            y, J = run(S, reader(n), log=log)
            assert y and S.extract(y) == x
            assert list(J) == list(S.J) + [t[-1] for t in log if t[0] == "ask"]
            assert len(J) <= z + E and log[-1][0] == "end"
            print("reply", x, len(J) - z, len(J), log[-1][3], flush=True)
        else:
            y = lift(S, slots, F, x)
            b = reader(n)(S.H, S.J)
            assert b[:2] in state(S, S.J, 0, 1)[0] and holds(y, [clause(*b)])
        tot += 1
        raw += 4 * len(list(combinations(range(len(S.paths)), 2)))
    print("unique", n, tot, S.H, z, E, raw, flush=True)


def all_signs():
    base = start(3, [])
    slots = template(3)
    answers = 0
    for mask in range(1 << len(slots)):
        F = [c for i, c in enumerate(slots) if mask >> i & 1]
        S = start(3, F)
        assert decode(base, slots, S.J) == F
        for x in product((0, 1), repeat=3):
            assert (lift(S, slots, F, x) is not None) == holds(x, F)
            answers += int(holds(x, F))
    print("signs", 1 << len(slots), answers, flush=True)


if __name__ == "__main__":
    small(False)
    small(True)
    controls()
    forced(3)
    forced(4)
    all_signs()
