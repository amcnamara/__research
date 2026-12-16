"""Prefix and reply controls for the construction with no fixed sites."""

from collections import Counter
from itertools import combinations, product
from random import Random

from checking_every_prefix_of_a_fixed_positive_matching import brute, saturate, step
from choosing_a_pair_when_every_site_can_change import (
    clause,
    cliques,
    construct,
    holds,
    least,
    matching,
    pairs,
    rounds,
    search,
    shrink,
    simplify,
)
from choosing_a_pair_without_finding_a_propagation_witness import parity
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import avoid
from keeping_one_solution_by_deleting_a_single_pair_pattern import list_up_to
from reading_a_signed_matching_without_any_fixed_site import decode, linked, read


def bit_test(n):
    """Every full binary pair table on n flexible distinct representatives.
    Absence choices can have additional implicit effects, require exact tables."""
    masks = {
        (i, j, u, v): sum(
            1 << w for w in range(1 << n) if (w >> i & 1, w >> j & 1) == (u, v)
        )
        for i, j in combinations(range(n), 2)
        for u, v in pairs
    }
    edges = list(combinations(range(n), 2))
    allbits = (1 << (1 << n)) - 1
    solved = faces = cuts = 0
    for p in product([None, *pairs], repeat=len(edges)):
        W = allbits
        for (i, j), r in zip(edges, p, strict=True):
            if r is not None:
                W &= ~masks[i, j, *r]
        if not all(
            (W & masks[i, j, u, v] != 0) == ((u, v) != r)
            for (i, j), r in zip(edges, p, strict=True)
            for u, v in pairs
        ):
            continue
        G = {e for e, r in zip(edges, p, strict=True) if r is None}
        solved += 1
        f = 0
        for d in range(n + 1):
            for S in combinations(range(n), d):
                if not all(e in G for e in combinations(S, 2)):
                    continue
                mask = sum(1 << i for i in S)
                assert any(
                    all((W >> j & 1) for j in range(1 << n) if not (j ^ a) & ~mask)
                    for a in range(1 << n)
                )
                f += 1
                for i in range(n):
                    if i in S or all(tuple(sorted((i, k))) in G for k in S):
                        continue
                    assert not all(
                        all(
                            any(
                                W >> a & 1 and (a >> i & 1) == b and (a >> j & 1) == u
                                for a in range(1 << n)
                            )
                            for j in S
                            for u in (0, 1)
                        )
                        for b in (0, 1)
                    )
                    cuts += 1
        assert f == W.bit_count()
        faces += f
    print("binary", n, solved, faces, cuts, flush=True)


def prefix_check(C, bank, width, reorder):
    T = C.history.copy()
    if reorder:
        rng = Random(reorder)
        m = len(C.joins)
        T = rng.sample(T[:m], m) + rng.sample(T[m:], len(T) - m)
    H = C.H
    total = 0
    rows = []
    for s in range(len(T) + 1):
        R = saturate(H, rows)
        E, K = step(H, R, bank, width)
        assert set(K) == set(E)
        assert {j for e in E for j in e} == set(range(H))
        if s < len(T):
            assert T[s][:2] in E
            total += len(E)
            rows.append(clause(*T[s]))
    return total, E


def verify(n, H, A, F, bank, width, t, *, order=()):
    req, profile = rounds(n, A, bank)
    assert req is None
    fixed, lit, L, _ = shrink(*profile)
    d = profile[1]
    groups = cliques(L, d, t)
    assert {i for g in groups for i in g} == set(L)
    Y = simplify(F, fixed, lit)
    C = construct(L, d, fixed, lit, Y, H, least(bank, width, t))
    T, u, bars, _ = decode(C.H, C.history)
    assert T == C.pos and u == C.owner
    absent = linked(len(T), bars)
    assert len(absent) == len(C.joins)
    assert len({tuple(r[:2]) for r in C.history}) == len(C.history)
    neg = Counter(-x for p in C.history for x in clause(*p) if x < 0)
    assert neg == Counter(range(1, H + 1))
    total, E = prefix_check(C, bank, width, 0)
    for r in order:
        _, K = prefix_check(C, bank, width, r)
        assert K == E
    W = list_up_to(n, A, 1 << n)
    assert W
    Z = []
    for x in W:
        y = C.push(x)
        assert all(holds(y, [clause(*p)]) for p in C.history)
        assert C.unpack(y) == x and holds(y, matching(H)) == holds(x, F)
        if holds(x, F):
            Z.append(x)
    assert Z
    for i, j in combinations(range(H), 2):
        a, c = sorted((L[abs(u[i + 1]) - 1], L[abs(u[j + 1]) - 1]))
        assert ((i, j) in E) == (a != c and len(d[a, c]) == 4)
        if (i, j) not in E:
            continue
        for s, z in pairs:
            m = i, j, s, z
            cut = C.pull(m)
            for x in Z:
                assert holds(x, [clause(*cut)]) == holds(C.push(x), [clause(*m)])
    if H <= 18:
        num, cnt = brute(H, C.history, bank, width)
        assert cnt == total
        R = list_up_to(H, [clause(*b) for b in C.history], num + 1)
        assert len(R) == num
        assert {y for y in R if holds(y, matching(H))} == {C.push(x) for x in Z}
    print(
        "order",
        n,
        H,
        len(C.history),
        len(C.joins),
        len(E),
        len(W),
        len(Z),
        total,
        len(order) + 1,
        flush=True,
    )
    return C


def controls():
    verify(3, 18, [], [], 2, 5, 3, order=(71,))
    left = [(-i, -j) for i in (1, 2, 3) for j in (4, 5, 6)]
    C = verify(6, 72, left, [(1, 2, -3), (4, -5, 6)], 2, 5, 3, order=(91, 173))
    # A natural reversal of the two phases would leave a single extension.
    last = [clause(*avoid(*a)) for a in C.links + C.joins[:-1]]
    i = C.pos[3][0]
    j = C.pos[6][0]
    sizes = tuple(
        len(list_up_to(72, last, 2, [i * (2 * s - 1), j * (2 * t - 1)]))
        for s, t in pairs
    )
    assert sizes == (2, 2, 2, 1)
    print("wrong first phase", sizes)
    verify(6, 72, [(-1, 2), (-2, 3)], [(1, 2, 4), (-2, 3, 6)], 3, 4, 3, order=(917,))
    verify(
        7,
        72,
        [(-1, 2), (1, -2), (3, 3), (-5, -6)],
        [(1, -3, 7), (3, 4, 2), (-2, -5, 4)],
        2,
        4,
        3,
    )


def runs():
    total = Counter()
    for n in (4, 5, 7, 8):
        for t in (2, 3):
            for b in (1, 3):
                stats = []
                for step_bit in (0, 1):
                    F = [
                        row
                        for i in range(1, n + 1)
                        for row in parity(
                            (i, i % n + 1, (i + 1) % n + 1), step_bit ^ (i % 2)
                        )
                    ]
                    W = [x for x in product(range(2), repeat=n) if holds(x, F)]
                    assert len(W) == 1
                    moves = []

                    def evaluate(H, J, moves=moves):
                        logs = []
                        e = read(H, J, width=4, log=logs)
                        assert e is not None and len(logs) == 1
                        _, _, _, rows = decode(H, J)
                        assert rows
                        moves.append(e)
                        return e

                    audit = []
                    assert (
                        search(n, F, evaluate, t=t, bank=b, width=4, log=audit) == W[0]
                    )
                    split = set()
                    for row in audit:
                        if row[0] == "split":
                            d = row[1]
                            for P in row[-1]:
                                assert (d, P) not in split
                                split.add((d, P))
                    cnt = Counter(r[0] for r in audit)
                    assert cnt["call"] == len(moves) and not cnt["stop"]
                    stats.append((cnt["call"], cnt["split"], cnt["short"], W[0]))
                    total.update(cnt)
                print("run", n, t, b, *stats, flush=True)
    bad = [
        tuple(i * s for i, s in enumerate(signs, 1))
        for signs in product((-1, 1), repeat=3)
    ]
    assert search(3, bad, read, t=2) is None
    assert search(3, [(1, 2, 3)], lambda H, J: (1, 1, 0, 1)) is None
    assert search(0, [], read) == ()
    assert search(0, [()], read) is None
    print("calls", sorted(total.items()), flush=True)


if __name__ == "__main__":
    bit_test(4)
    controls()
    runs()
