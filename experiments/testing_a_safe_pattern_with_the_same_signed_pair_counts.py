"""Check every forced answer at one signed pair on the same signed projections."""

from collections import Counter
from itertools import combinations, product

from checking_the_scope_of_one_coordinate_at_a_time import renamed
from choosing_a_pair_without_finding_a_propagation_witness import pivots
from choosing_a_safe_pattern_from_four_triples_at_a_time import (
    decoded,
    parse,
    recover_word,
)
from choosing_one_safe_pair_from_the_signed_occurrence_graph import trial
from testing_every_pair_of_a_uniquely_forced_balanced_formula import (
    complete,
    flip,
    key,
    lex_pair,
    make,
    triples,
    xor,
)


def frame(n, r, seed=14, linear="scopes"):
    E = triples(n, r, 2 * r, seed, linear=linear)
    return [(tuple(i for i, c in t), (0, t[0][1]) if t[0][1] else (1, 2)) for t in E]


def terms(E, z, ambiguous=(), overrides=()):
    for j, (ids, ab) in enumerate(E):
        # Each group ranks its own label first, then all remaining in order.
        # The selected parity is imposed only when no argument is outside.
        p = sum(z[i] == ab[1] for i in ids) % 2
        if ab[0] == 0:
            for i in ids:
                if i in ambiguous and z[i] not in ab:
                    p ^= 1
        if j in overrides:
            p ^= 1
        for d in product(ab, repeat=3):
            if sum(x == ab[1] for x in d) % 2 != p:
                yield tuple(zip(ids, d, strict=True))


def formula(z, E, ambiguous=(), overrides=()):
    n = len(z)
    t = list(terms(E, z, ambiguous, overrides))
    H, F, A, _ = make(n, t, [0] * n)
    actual = {
        i: int(i <= 3 * n and (i - 1) % 3 == z[(i - 1) // 3]) for i in range(1, H + 1)
    }
    assert trial(actual, F, A)
    return H, F, A, actual, t


def fingerprint(G):
    # Full first and second sign counts, before any reorientation.
    first = Counter(x for C in G for x in C)
    pairs = Counter(tuple(sorted((x, y))) for C in G for x, y in combinations(C, 2))
    return first, pairs


def chronological(K):
    return [
        (abs(a) - 1, abs(b) - 1, int(a < 0), int(b < 0))
        for x, y in K
        for a, b in [sorted((x, y), key=abs)]
    ]


def compare(n, r, seed, linear="scopes"):
    E = frame(n, r, linear=linear)
    H, F, A, _, _ = formula([0] * n, E)
    G, J, M = renamed(F, A, H, seed)
    assert parse(G)
    i, j = lex_pair(M, n)
    P, Q = key(M, i), key(M, j)
    old = fingerprint(G)
    assert set(old[0].values()) == {1, 24 * r}
    report = []
    for a, b in product(range(2), repeat=2):
        z = [0] * n
        for x, v in ((i, a), (j, b)):
            z[(x - 1) // 3] = ((x - 1) % 3 + int(not flip(M, x, v))) % 3
        _, F, _, ans, T = formula(z, E)
        Y, K, L = renamed(F, A, H, seed)
        assert K == J and L == M and old == fingerprint(Y)
        perm = {key(M, i): flip(M, i, x) for i, x in ans.items()}
        assert trial(perm, Y, K) and (perm[P], perm[Q]) == (a, b)
        log = []
        move = decoded(H, Y, chronological(K), [(P - 1, Q - 1)], log)
        assert move == (P - 1, Q - 1, 1 - a, b)
        count = None
        if n <= 54:
            W, count = complete(n, T, 50000)
            assert W == [tuple(z)]
        else:
            assert recover_word(H, Y, K) == perm
        report.append((count, len(log), log[-1][0], xor(F)))
    print(
        "fixed graph",
        n,
        r,
        H,
        len(F),
        len(J),
        seed,
        P,
        Q,
        len(old[1]),
        report,
        flush=True,
    )


def ambiguity(n, r):
    E = frame(n, r)
    z = [1] + [0] * (n - 1)
    # Every row of the third layer is already satisfied outside the
    # two options. Flip just one parity to spoil its linear equations.
    fliprow = len(E) - 1
    H, F, A, _, T = formula(z, E, [0], [fliprow])
    W, count = complete(n, T, 50000)
    assert W == [tuple([a] + z[1:]) for a in (1, 2)]
    block = [
        sum(1 << (i + 1) for i in t) + int(j == fliprow)
        for j, (t, B) in enumerate(E)
        if B == (1, 2)
    ]
    assert 0 in pivots(block)
    for seed in (37, 38):
        G, J, M = renamed(F, A, H, seed)
        assert xor(F) is None
        # All earlier targets in the designed history allow none or one.
        p = key(M, 2)
        q = key(M, 3)
        values = []
        for first in (False, True):
            test = J + [(-M[4], M[2] if first else M[3])]
            y = recover_word(H, G, test)
            assert trial(y, G, test)
            pair = flip(M, 2, y[p]), flip(M, 3, y[q])
            assert pair == (int(first), int(not first))
            values.append((y[p], y[q]))
        # Two bans at the initial relaxed cube can force BOTH true.
        T = [(-M[4], M[2]), (-M[7], M[3])]
        both = recover_word(H, G, T)
        assert trial(both, G, T) and flip(M, 2, both[p]) and flip(M, 3, both[q])
        assert recover_word(H, G, J + T) is None
        print(
            "two choices", n, seed, count, p, q, values, (both[p], both[q]), flush=True
        )


def tables():
    # Numerators on denominator 27. Fix the omitted colour at each
    # position independently, and allow a fixed global signed law.
    V = list(product(range(3), repeat=3))
    checks = 0
    for absent in V:
        use = [sorted({0, 1, 2} - {c}) for c in absent]
        for phase in (0, 1):
            bad = {
                tuple(use[i][j] for i, j in enumerate(bits))
                for bits in product(range(2), repeat=3)
                if sum(bits) % 2 == phase
            }
            mass = {
                v: (
                    1
                    if any(x == y for x, y in zip(absent, v, strict=True))
                    else 2 * int(v not in bad)
                )
                for v in V
            }
            charge = {v: (-1) ** v.count(2) for v in V}
            for t in bad:
                for v in V:
                    if all(
                        z == x or z == y for z, x, y in zip(v, t, absent, strict=True)
                    ):
                        sign = (-1) ** sum(
                            x == y for x, y in zip(v, absent, strict=True)
                        )
                        charge[v] -= sign * (-1) ** t.count(2)
            assert sum(mass.values()) == 27 and sum(charge.values()) == 1
            assert {x for x in V if not mass[x]} == bad
            assert all(charge[v] == 0 for v in bad)
            for i, j in combinations(range(3), 2):
                for a, b in product(range(3), repeat=2):
                    part = [x for x in V if (x[i], x[j]) == (a, b)]
                    assert sum(mass[v] for v in part) == 3
                    assert sum(charge[v] for v in part) == (-1) ** ((a, b).count(2))
                    checks += 1
    print("row marginals", checks, flush=True)


if __name__ == "__main__":
    tables()
    for n, r in [(30, 3), (36, 4), (54, 8)]:
        for seed in (37, 38):
            compare(n, r, seed)
        ambiguity(n, r)
    for seed in (37, 38):
        compare(489, 2, seed, True)
