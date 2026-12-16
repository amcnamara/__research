"""Independent implication tables for every prefix, decoded inputs and callers."""

from collections import Counter
from itertools import combinations, product

from choosing_a_pair_without_finding_a_propagation_witness import parity
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    clause,
    encode,
    holds,
    list_up_to,
    matching,
    pairs,
    rounds,
    search,
)
from keeping_one_solution_by_deleting_a_single_pair_pattern import core
from reading_a_forced_pattern_from_the_history_alone import read


def saturate(n, A):
    R = [1 << i for i in range(2 * n)]
    for x, y in A:
        p = 2 * (abs(x) - 1) + int(x > 0)
        q = 2 * (abs(y) - 1) + int(y > 0)
        R[p ^ 1] |= 1 << q
        R[q ^ 1] |= 1 << p
    for i in range(len(R)):
        r = R[i]
        inds = 1 << i
        R = [a | r if a & inds else a for a in R]
    forced = 0
    for i, r in enumerate(R):
        if r & 1 << (i ^ 1):
            forced |= 1 << (i ^ 1)
    both = (4**n - 1) // 3
    assert forced & (forced >> 1) & both == 0
    return [r | forced for r in R]


def count(R, taken, cap, even):
    if taken & (taken >> 1) & even:
        return 0
    pending = even & ~(taken | (taken >> 1))
    if not pending or cap == 1:
        return 1
    if cap == 2:
        return 2
    p = (pending & -pending).bit_length() - 1
    a = count(R, taken | R[p], cap, even)
    return a if a == cap else a + count(R, taken | R[p + 1], cap - a, even)


def step(n, R, bank, width):
    even = (4**n - 1) // 3
    edges = {}
    for i, j in combinations(range(n), 2):
        C = [count(R, R[2 * i + u] | R[2 * j + v], bank, even) for u, v in pairs]
        if all(C):
            assert min(C) >= bank, (i, j, C)
            edges[i, j] = 1
    return edges, core(n, edges, width)


def brute(n, J, bank, width):
    M = (1 << (1 << n)) - 1
    x = []
    for i in range(n):
        mask = (1 << (1 << i)) - 1
        for j in range(i + 1, n):
            mask |= mask << (1 << j)
        x.append((mask, M ^ mask))
    rows = {
        (i, j): [x[i][a] & x[j][b] for a, b in pairs]
        for i, j in combinations(range(n), 2)
    }
    total = 0
    for i, j, u, v in J:
        edges = set()
        for p, T in rows.items():
            C = [(g & M).bit_count() for g in T]
            if min(C):
                assert min(C) >= bank
                edges.add(p)
        assert (i, j) in core(n, edges, width)
        M &= ~(x[i][u] & x[j][v])
        total += len(edges)
    return M.bit_count(), total


def verify(n, A, F, bank, width):
    small, P = rounds(n, A, bank)
    assert small is None
    T = encode(n, F, P, bank, width)
    H = T.H
    assert 2 * len(T.history) < 5 * H
    rows = []
    tests = 0
    for q in T.history:
        E, K = step(H, saturate(H, rows), bank, width)
        tests += len(E)
        assert q[:2] in K
        rows.append(clause(*q))
    E, K = step(H, saturate(H, rows), bank, width)
    assert set(E) == set(K)
    W = list_up_to(n, A, 1 << n)
    Z = [x for x in W if holds(x, F)]
    for x in W:
        y = T.push(x)
        assert T.unpack(y) == x and holds(y, rows)
        assert holds(y, matching(H)) == (x in Z)
    # Independently traverse every assignment of every ordered path.
    # Test closure in the actual matching, not just the logical clauses.
    L = [x for x in list_up_to(H, rows, 30000)]
    assert len(L) < 30000
    by = {T.push(x) for x in Z}
    assert by == {y for y in L if holds(y, matching(H))}
    for i, j in combinations(range(H), 2):
        full = {(x[i], x[j]) for x in L} == set(pairs)
        assert full == ((i, j) in E)
        if not full:
            continue
        for u, v in pairs:
            move = i, j, u, v
            cut = T.pull(move)
            assert len(P[1][cut[0] + 1, cut[1] + 1]) == 4
            for x in Z:
                assert holds(T.push(x), [clause(*move)]) == holds(x, [clause(*cut)])
    if H <= 18:
        assert brute(H, T.history, bank, width) == (len(L), tests)
    print(
        "prefix",
        H,
        bank,
        width,
        len(T.history),
        len(T.pos),
        len(T.joins),
        tests,
        len(E),
        len(W),
        len(L),
        len(Z),
        flush=True,
    )
    return T


def examples():
    verify(3, [], [(1, 2, -3)], 1, 1)
    verify(3, [(1, 2), (1, 3)], [(1, 2, -3)], 1, 1)
    verify(4, [(1, 2)], [(1, 2, -3), (1, -1, 2), (2, 3, -4), (1, 2, 2)], 2, 3)
    verify(5, [(1, 2), (-2, 3)], [(1, -3, 4), (2, 4, 5)], 2, 3)
    verify(
        6,
        [(-1, 2), (-2, 1), (3, 3), (-4, -5)],
        [(1, -2, -5), (-1, -3, -4), (-4, 5, -6)],
        2,
        2,
    )


def iterative():
    # The reply receives only H and J, without source or inverse site map.
    # Four 3-XOR equations with invertible incidence over the binary field.
    stats = Counter()
    for bits in product(range(2), repeat=4):
        F = []
        for t in combinations(range(1, 5), 3):
            F += parity(t, sum(bits[i - 1] for i in t) % 2)
        for bank in (1, 2, 4):
            log = []
            assert (
                search(4, F, lambda H, J: read(H, J, 1), bank=bank, width=1, log=log)
                == bits
            )
            stats.update((bank, op[0]) for op in log)
            if bank == 1:
                assert len(log) == 7 and log[-1][0] == "end"
    # A wrong but valid answer may lose the only solution, never create one.
    _, profile = rounds(4, [], 1)
    R = encode(4, F, profile)
    i, j = 0, 1
    y = R.push((1,) * 4)
    assert search(4, F, lambda _h, _j: (i, j, y[i], y[j])) is None
    for bad in (None, (0, 0, 0, 1), (0, 300, 1, 1), (0, 1, 1, 3), ("x", 1, 0, 0)):
        assert search(4, F, lambda _h, _j, b=bad: b) is None
    dead = [
        tuple((1 - 2 * v) * j for j, v in enumerate(bits, 1))
        for bits in product(range(2), repeat=3)
    ]
    assert search(3, dead, lambda H, J: (0, 1, 0, 0)) is None
    print("logical caller", sorted(stats.items()), flush=True)


if __name__ == "__main__":
    iterative()
    examples()
