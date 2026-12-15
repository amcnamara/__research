"""Positive and negative dense checks, including arbitrary signed raw names."""

from collections import Counter
from functools import cache
from itertools import product
from math import prod
from random import Random

from answering_small_public_views_of_the_matching_program import Scopes
from checking_matching_requests_without_the_construction_labels import shuffle
from keeping_one_unseen_release_in_the_ternary_strip import Paired
from programming_a_single_ternary_strip_by_matching_requests import encode, pad
from reading_dense_ternary_equations_on_the_actual_strip import Strip
from recovering_the_clause_matrix_of_a_single_ternary_strip import recover
from releasing_one_vertex_of_a_programmed_matching import Model, valid
from routing_low_degree_queries_to_active_ternary_sites import (
    Carrier,
    Frontier,
    circuit,
    forward,
    product_test,
    routes,
    target_forms,
    terms,
)


def routed():
    rng = Random(1854)
    peak = 0
    for s in (2, 3, 4, 6):
        M = Model(s, [(), (-1, 2), (1, 3, -2)])
        K = Scopes(M)
        for i in range(10):
            x = [int(rng.randrange(7) == 0) for _ in range(M.h)]
            x[i % M.h] = 1
            G = set(range(M.h))
            for cap in range(1, M.h + 1):
                path = routes(M, G, x, cap)
                if path is not None:
                    break
            assert path is not None
            counts = Counter(e for p in path.values() for e, _ in p)
            peak = max(peak, cap)
            assert max(counts.values(), default=0) <= cap
            fixed = {M.one: 1}
            for j, v in enumerate(x):
                a, b = M.digits[j]
                fixed.update({a: v, b: 0})
            T = Carrier(M, G, set(), set(), x, {}, fixed, K, path)
            for _ in range(2):
                initial = {k: rng.choice(y) for k, y in T.tape.items() if k[0] != "sum"}

                def project(seed, T=T, M=M):
                    def ask(key):
                        if key[0] == "sum":
                            return (
                                sum(a * seed[v] for v, a in T.forms[key[1]].items())
                                % M.mod
                            )
                        return seed[key]

                    return T.bits(ask)

                b = project(initial)
                w = {v: b(v) for v in range(1, M.B + 1)}
                assert valid(w, M.cnf)
                # Retraction: reset the baseline to the projected labels.
                # Every demand already holds, so no labelled bit changes.
                base = initial.copy()
                for e, slots in enumerate(M.bits):
                    z = sum(w[v] << j for j, v in enumerate(slots))
                    base["y", e] = z % M.mod
                    base["alt", e] = int(z == M.mod)
                new = project(base)
                assert all(new(v) == w[v] for v in range(1, M.B + 1))
    print("routed and retracted", 80, "largest minimum load", peak, flush=True)


def automata():
    rng = Random(1854)
    yes = 0
    stats = []
    for i in range(180):
        mod = (3, 5, 7, 9)[i % 4]
        order = {j: j for j in range(1, 4)}
        rows = [(-1, 2), (1, 2, 3)] if i % 2 else [(2, -3)]
        U = Frontier(rows, {}, order)
        keys = [("s", 1), ("s", 2), ("s", 3), ("y", 0), ("y", 1)]
        tape = {k: range(2 if k[0] == "s" else mod) for k in keys}
        F = {e: {v: rng.randrange(-1, 2) for v in keys} for e in range(3)}
        if i % 3 == 0:
            for row in F.values():
                row["y", 1] = -row["y", 0]
        # Each summand is an indicator of both ordinary bits and residues.
        P = Counter()
        for _ in range(1 + i % 7):
            items = [(k, rng.randrange(2)) for k in keys[:3] if rng.randrange(3) == 0]
            items.extend(
                (("sum", e), rng.randrange(mod)) for e in range(3) if rng.randrange(2)
            )
            P[tuple(sorted(items))] += rng.choice([1, 2])

        def hit(assignment, keys=keys, F=F, P=P, mod=mod, rows=rows):
            w = {k: assignment.get(k, 0) for k in keys}
            if not valid({j: w["s", j] for j in (1, 2, 3)}, rows):
                return False
            for e, q in F.items():
                w["sum", e] = sum(w[k] * a for k, a in q.items()) % mod
            return bool(
                sum(c for r, c in P.items() if dict(r).items() <= w.items()) % 3
            )

        ok = any(hit(dict(zip(keys, z, strict=True))) for z in product(*tape.values()))
        assignment = forward(P, F, mod, tape, U, stats)
        assert (assignment is not False) == ok
        if ok:
            assert hit(assignment)
            yes += 1
    print("weighted", yes, 180 - yes, "peak", max(t[2] for t in stats), flush=True)


def charged():
    # Check true and false on a receiver with a nonzero path load.
    M = Model(2, [(), ()])
    K = Scopes(M)
    A = Paired(M, 3)
    targets = dict.fromkeys(range(M.h), 2)
    X = [1] * (M.h - 1) + [0]
    G = set(range(M.h))
    fixed = {M.one: 1}
    for j, z in enumerate(X):
        p, q = M.digits[j]
        fixed[p] = z
        fixed[q] = 0
    T = Carrier(M, G, set(), set(), X, targets, fixed, K, routes(M, G, X, 2))
    e = next(iter(T.traffic))
    # Ask for a bit of a label whose free operand cancels.
    assert T.forms[e]["y", e] == 0
    stats = []
    for v in (1, 0):
        w, ask = T.search([{(M.bits[e][0],): 1, (): -v}], lambda w, ask: w, stats)
        assert w[M.bits[e][0]] == v
        assert ask(("y", e)) == 0
    # Combine one unfixed boundary digit, an arithmetic test there
    # and a nonzero load at its other endpoint.
    X[7], X[4] = 1, 0
    fixed[M.digits[7][0]], fixed[M.digits[4][0]] = 1, 0
    G.remove(0)
    E = {edge for edge, _ in M.ports[0]}
    for f in E:
        fixed.update(dict.fromkeys(M.bits[f], 0))
    p = M.bits[0][0]
    del fixed[p]
    fixed[M.pay[0]] = 1
    fixed.update(dict.fromkeys(M.digits[M.h], 1))
    branch = Carrier(M, G, {0}, E, X, targets, fixed, K, routes(M, G, X, 2))
    j = next(iter(branch.traffic))
    assert branch.forms[j]["s", p] != 0
    for t in (0, 1):
        # At zero charge the window with pay one fails, at one it holds.
        z = branch.search(
            [
                {(p,): 1, (): -t},
                {(M.test[0],): 1, (): -1},
                {(M.bits[j][0],): 1, (): -1},
            ],
            lambda w, ask: w,
            stats,
        )
        assert bool(z) == bool(t)
    # Freeze every target on a false source. Ask one dense question.
    # Since every target includes its second bit, each pay equals one.
    P = {(x,): 1 for x in M.pay}
    for v in range(3):
        w = circuit(A, {}, [P | {(): -v}], targets)
        assert w is not None and bool(w) == (v == M.h % 3)
    print("routed register", stats, "pay sum only", M.h % 3, flush=True)


def mixed():
    # Eliminate arbitrary T columns after fixing Z. Compare with literal
    # enumeration, then use the residues together with label corrections.
    rng = Random(1854)
    got = 0
    for dim in range(1, 7):
        for _ in range(40):
            rows = [
                (dict(enumerate(rng.choices(range(3), k=dim))), rng.randrange(3))
                for _ in range(rng.randrange(dim + 2))
            ]
            fixed = {j: rng.randrange(3) for j in range(dim) if rng.randrange(6) == 0}
            expected = {
                t
                for t in product(range(3), repeat=dim)
                if all(t[j] == v for j, v in fixed.items())
                and all(
                    (sum(t[j] * v for j, v in row.items()) - b) % 3 == 0
                    for row, b in rows
                )
            }
            F = target_forms(dim, rows, fixed)
            assert bool(expected) == bool(F)
            if not F:
                continue
            free = sorted({k for a, g in F.values() for k in g})
            image = set()
            for z in product(range(3), repeat=len(free)):
                u = dict(zip(free, z, strict=True))
                image.add(
                    tuple(
                        (F[j][0] + sum(c * u[k] for k, c in F[j][1].items())) % 3
                        for j in range(dim)
                    )
                )
            assert image == expected
            got += 1
    print("target planes", got, 240 - got, flush=True)

    M = Model(2, [(), (1, -2)])
    A = Paired(M, 4)
    # rank one on Z, rank seven on T. Duplicate a mixed row.
    first = ({1: 1, 2: 2, 4: 1, 5: 2}, 2)
    rows = [first, first] + [({4 + j: 1, 4 + j + 1: -1}, 1) for j in range(1, 7)]
    a, b = M.digits[M.h]
    results = []
    for rhs in range(3):
        f = {(a,): 1, (b,): 2, (): -rhs}
        w = circuit(A, {}, [f], linear=rows)
        assert w and (w[a] + 2 * w[b]) % 3 == rhs
        z = [w[M.digits[i][0]] for i in range(A.count)]
        v = [z[i] + z[i + 1] for i in range(0, 8, 2)] + [
            w[x] + w[y] for x, y in M.digits[M.h :]
        ]
        assert all((sum(v[i] * c for i, c in q.items()) - r) % 3 == 0 for q, r in rows)
        results.append(v[4:])
    assert circuit(A, {}, [{(a,): 1, (b,): 2, (): -1}], {0: 2}, rows) is False
    print("mixed rank", results, flush=True)


def raw(seed):
    C, J, L = encode(3, [1, -1], [{0, 2}, {0, 2}], seed)
    D, tr = shuffle(pad(C, J), seed + 14)
    R = recover(D)
    rng = Random(1854 + seed)
    # An extra true pin on a displayed bit.
    q = tr(L[1][1])
    fixed = {abs(q): int(q > 0)}
    S = Strip(R, fixed)
    U = Frontier([], {}, {})
    signedA, signedB = map(tr, (L[0][1], L[2][1]))
    # The formal query enumerates every residue. The zero linear form
    # takes only the first. Either fictitious choice would leave the
    # positive row without a flag history.
    i = next(
        v
        for v, name in R.names.items()
        if S.by[S.edge[S.link[name]][0]][1:] == ("E", 1, 0)
    )
    tape = S.tape | {("sum", 0): range(3)}
    target = S.recover((1, 1, 0).__getitem__, lambda key: 0)[i]

    def trial(ask):
        b = (int(ask(("sum", 0)) == 0), 1, 0)
        word = S.reader(b.__getitem__, ask)
        return lambda v: int(word(v) == target)

    P = terms(trial, {(i,): 1}, tape)
    assert P and all((("sum", 0), 0) in r for r in P)
    assert forward(P, {0: {}}, 3, tape, U) is not False
    print("impossible flag histories skipped", seed, flush=True)
    f = {(abs(a),): 1 if a > 0 else -1 for a in (signedA, signedB)}
    const = sum(a < 0 for a in (signedA, signedB))
    count = 0
    dims = []
    for a, c in product(range(2), repeat=2):
        b = (a, c, 1 - a)
        assert S.permits(b.__getitem__) == bool(c)
        if not c:
            continue
        for _ in range(2):

            @cache
            def ask(i, S=S):
                return rng.choice(S.tape[i])

            S.recover(b.__getitem__, ask)
        old = S.recover(b.__getitem__, lambda _k: 0)
        second = S.recover(b.__getitem__, lambda _k: 1)
        # Force a different private resolution without changing rails.
        q2 = next(j for j in sorted(R.names) if old[j] != second[j])
        flip = {(q2,): 1, (): -second[q2]}
        P = terms(
            lambda ask, b=b: S.reader(b.__getitem__, ask), product_test([flip]), S.tape
        )
        extra = forward(P, {}, 3, S.tape, U, dims)
        assert (
            extra
            and S.recover(b.__getitem__, lambda k, p=extra: p.get(k, 0))[q2] != old[q2]
        )
        for target in range(3):
            poly = f | {(): const - target}
            # Both rails occur in the same test. Nonzero private choices
            # can realize other paths but must preserve their exact sum.
            P = terms(
                lambda ask, b=b: S.reader(b.__getitem__, ask),
                product_test([poly]),
                S.tape,
            )
            prefix = forward(P, {}, 3, S.tape, U, dims)
            assert (prefix is not False) == (target == 1)
            if target == 1:
                w = S.recover(b.__getitem__, lambda k, p=prefix: p.get(k, 0))
                assert sum(v * prod(w[i] for i in r) for r, v in poly.items()) % 3 == 0
                count += 1
    print(
        "raw",
        seed,
        len(D),
        q,
        signedA,
        signedB,
        count,
        max(t[2] for t in dims),
        flush=True,
    )


if __name__ == "__main__":
    automata()
    mixed()
    charged()
    for seed in (37, 38):
        raw(seed)
    routed()
