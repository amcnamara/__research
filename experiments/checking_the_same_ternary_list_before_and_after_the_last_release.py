"""Direct proper-clause tests, plus the sparse matrix before the quadratic-size print."""

from itertools import product
from random import Random
from types import SimpleNamespace

from checking_matching_requests_without_the_construction_labels import shuffle
from programming_a_single_ternary_strip_by_matching_requests import evaluate, pad
from releasing_one_vertex_of_a_programmed_matching import (
    Model,
    fill,
    proper,
    recognize,
    signed,
    valid,
)


def chain(h, case):
    u = h // 2
    F = [row for i in range(1, u) for row in ((-i, i + 1), (i, -i - 1))]
    return (
        F
        + ([(1, u)] if case else [(-1, -u)])
        + ([(-1, -u)] if case == 2 else [(1, -1)])
    )


def sparse(M, pin):
    b, sgn, r, a = M.matrix()
    n, k = len(sgn), 18 * b + 10
    k = 1 + 6 * n * ((k + 6 * n - 2) // (6 * n))
    p = SimpleNamespace(
        B=b,
        signs=sgn,
        rows=r,
        fixed={},
        observed=[(a[i][1] - 1, a[i][1], t) for i, t in pin.items()],
    )
    ref, fixed = recognize(p)
    assert ref.cnf == M.cnf and fixed == pin
    w = ref.solve(fixed)
    if w:
        bits = [w[i + 1] for i in range(M.B)]
        assert evaluate(bits + [1 - x for x in bits], sgn, r)
    # A size audit, not a materialization claim.
    print("matrix", M.h, b, n, "base clauses if expanded", 540 * n * k, flush=True)


def proper_query(M, W, pins, seed):
    assert W
    D, Z = proper(M.cnf, W)
    assert all(len(r) == len(set(map(abs, r))) == 3 for r in D)
    F, tr = shuffle(D, seed)
    U = {abs(tr(j)): int(w == (tr(j) > 0)) for j, w in Z.items()}
    assert valid(U, F)
    T = [tr(M.trits[i][t]) for i, t in sorted(pins.items())]
    H = pad(F, T)
    V = U | dict.fromkeys(range(len(U) + 1, len(U) + 2 * len(T) + 1), 0)
    assert valid(V, H)
    return len(D), len(H), [tr(v) for v in M.trits[M.h]]


def releases(s, case):
    M = Model(s, chain(2 * s * s, case))
    h = M.h
    active = dict.fromkeys(range(h), 0)
    ref = M.solve(active)
    assert (ref is False) == (case == 2)
    for t in range(3):
        W = M.solve(active | {h: t})
        if t == case and case != 2:
            assert W
        else:
            assert W is False
    target = [2] * h
    for z in range(h) if s <= 2 else (0, h // 2, h - 1):
        pins = active | {h + i: t for i, t in enumerate(target)}
        del pins[z]
        w = M.solve(pins)
        assert w and all(signed(w, M.trits[i][t]) for i, t in pins.items())
    sparse(M, active)
    for seed in (37, 38):
        pins = active | {h: case}
        if case == 2:
            del pins[0]
        w = M.solve(pins)
        print("direct", s, case, seed, *proper_query(M, w, pins, seed), flush=True)


def gate_checks():
    r = Random(1854)
    checks = 0
    for s in (1, 2, 3, 4):
        M = Model(s, [(), (2,)])
        # Exercise all residues on both sides of the bipartition.
        for x in range(M.mod):
            for p in (0, 1):
                low = x
                high = x + 9 * M.mod
                for S in (low, high):
                    z = (S & M.mod) + (S >> M.width)
                    z = (z & M.mod) + (z >> M.width)
                    assert (z if z != M.mod else 0) == x
                    assert ((x - p) % M.mod <= 8) == (x in range(p, p + 9))
        for i in range(16):
            h = M.h
            a = [r.randrange(M.mod + 1) for _ in M.edges]
            p = [r.randrange(2) for _ in range(h)]
            p[0] = p[1] = 1
            w = M.evaluate([1] * h, [0] * h, p, a)
            assert valid(w, M.cnf)
            for j, E in enumerate(M.ports):
                e = (sum(d * a[u] for u, d in E) - p[j]) % M.mod
                assert (e <= 8) == bool(signed(w, M.test[j]))
                checks += 1
        # Leave each vertex in turn as the only relaxed equation.
        pay = [1] * h
        for j in range(h):
            f = fill(h, M.edges, M.mod, j, pay)
            bad = M.evaluate([0] * h, [2] * h, pay, f)
            assert [k for k, t in enumerate(M.test) if not signed(bad, t)] == [j]
            assert sum(not any(signed(bad, x) for x in clause) for clause in M.cnf) == 1
            X = [int(z == j) for z in range(h)]
            assert valid(M.evaluate(X, [2] * h, pay, f), M.cnf)
    print(
        "gates",
        checks,
        "single-release witnesses",
        sum(2 * s * s for s in range(1, 5)),
        flush=True,
    )


def all_small():
    # All assignments to the four exposed trits. X=00 leaves only T=10.
    M = Model(1, [(1,), (-2,)])
    words = []
    for v in product(range(3), repeat=4):
        x, t = list(v[:2]), list(v[2:])
        w = M.witness(x, t)
        assert bool(w) == (any(x) or t == [1, 0])
        if w:
            words.append(v)
    assert len(words) == 73
    lines = [
        v for v in product(range(3), repeat=4) if next((i for i in v if i), 0) == 1
    ]

    def dot(v, w):
        return sum(i * j for i, j in zip(v, w, strict=True)) % 3

    for i, v in enumerate(lines):
        for u in lines[:i]:
            assert len({(dot(v, w), dot(u, w)) for w in words}) == 9
    assert len(lines) == 40
    print(
        "visible",
        len(words),
        len(lines) * (len(lines) - 1) // 2,
        "independent pairs of directions",
    )


if __name__ == "__main__":
    all_small()
    gate_checks()
    for s in (2, 4, 6):
        for case in (0, 1, 2):
            releases(s, case)
