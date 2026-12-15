"""Recover an unsigned switch region next to an unavoidable signed triple.

The two terminal permutations can have different minimum supports.
Only an incidence test and checked finite tables identify the region.
"""

from itertools import permutations

from checking_translated_intervals_on_the_old_ternary_readings import EIGHT
from reading_three_unavoidable_reversals_on_a_ternary_chart import (
    legal,
    read,
    solve,
    three,
)
from separating_two_arcs_by_a_centred_ternary_change import (
    Random,
    printed_rows,
    transformed,
)
from switches_for_a_late_third_colour_in_the_signed_clauses import (
    SWITCH,
    WHEEL,
    positive_table,
    two_colours,
)

N0 = (4, 6, 8)


def attach(d):
    assert d >= 4 and not d % 2

    def base(r, c):
        return 16 + 10 * ((r % d) * d + c % d)

    A = list(EIGHT) + [-1] * (10 * d * d)
    for r in range(d):
        for c in range(d):
            b = base(r, c)
            west = base(r, c - 1) + 5
            if c == 1 and r in (0, d // 2):
                old = 10 + int(r > 0)
                A[EIGHT.index(old)] = west
                west = old
            inputs = [west, base(r - 1, c) + 8]
            A[b : b + 10] = [b + j if j < 10 else inputs[j - 10] for j in WHEEL[:10]]
    assert sorted(A) == list(range(len(A)))
    return A


def packet(A, N, seed):
    return transformed(printed_rows(3 * len(A), three(A, N)), Random(seed))


def tiles(P, N):
    adj = [set() for _ in P]
    h = {e: i for i, R in enumerate(P) for e in R[:2]}
    for i, R in enumerate(P):
        for j in R[2:]:
            adj[i].add(h[j])
            adj[h[j]].add(i)
    used = set()
    tables = []
    for i, S in enumerate(adj):
        if len(S) != 4 or any(len(S & adj[j]) != 2 for j in S):
            continue
        G = S | {i}
        if any(len(set(P[j])) != 4 or set(N).intersection(P[j]) for j in G):
            continue
        entry = positive_table([P[j] for j in sorted(G)])
        if not entry or set(entry[1]) != SWITCH:
            continue
        if G & used:
            return
        used.update(G)
        tables.append(entry)
    if not used:
        return
    head = {e: i for i, (r, _) in enumerate(tables) for e in r[:2]}
    tail = {e: i for i, (r, _) in enumerate(tables) for e in r[2:]}
    U = sorted(head.keys() - tail.keys())
    V = sorted(tail.keys() - head.keys())
    if len(U) != 2 or len(V) != 2:
        return
    return [R for i, R in enumerate(P) if i not in used], tables, head, tail, U, V


def route(P, N, e, v, log, *, longer=False):
    T = tiles(P, N)
    if not T:
        return
    core, tables, head, tail, U, V = T
    if not any(set(R[2:]) == set(U) for R in core):
        if not any(set(R[:2]) == set(V) for R in core):
            return
        Q = [(z, t, x, y) for x, y, z, t in P]
        X = route(Q, N, e, (-v) % 3 if e in N else v, log, longer=longer)
        if X:
            return {j: (-w) % 3 if j in N else w for j, w in X.items()}
        return X
    if e not in {j for R in core for j in R[2:]} or e in U:
        return
    rename = dict(zip(U, V))
    reduced = [tuple(rename.get(j, j) for j in R) for R in core]
    X = solve(reduced, N, e, v, log)
    if not X:
        return X
    edges = {j: (tail.get(j, -1), head.get(j, -1)) for j in head.keys() | tail.keys()}
    Y = {j: X[j] for j in V}
    # Charge the nonzero trit first when the second one is zero.
    labels = sorted(set(Y.values()), reverse=True)
    answers = []
    for Z in permutations(Y.values()):
        pins = {j: labels.index(w) for j, w in (Y | dict(zip(U, Z))).items()}
        colours = two_colours(edges, pins)
        if colours is False:
            continue
        A = {j: labels[t] for j, t in colours.items()}
        cost = sum(A[j] != 0 for j in head.keys() & tail.keys())
        for rim, D in tables:
            A.update(D[tuple(A[j] for j in rim)])
        assert legal(P, N, X | A)
        answers.append((cost, X | A))
    assert answers
    answers.sort(key=lambda p: p[0])
    log.append(("switches", len(tables), tuple(labels), tuple(c for c, _ in answers)))
    return answers[-1 if longer else 0][1]


def test(d):
    A = attach(d)
    for seed in (37, 38):
        C, K = packet(A, N0, seed)
        k = K[58]
        old = read(C, k)
        L = []
        W = read(C, k, L, backend=route)
        Z = read(C, k, backend=lambda *args: route(*args, longer=True))
        print(d, len(C), k, bool(old), L, flush=True)
        assert old is None and W and Z and W != Z
        assert L[-2][3] == (d - 1, d + d // 2 - 1)
        assert L[-1][-1] and L[0][-2:] == (3, 1)


if __name__ == "__main__":
    for d in (4, 6, 8, 10):
        test(d)
