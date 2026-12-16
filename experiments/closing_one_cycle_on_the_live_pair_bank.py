"""Count bans and changing probes on genuine parity inputs to SafeFind.

Use one extra edge over a tree. All addresses depend on the width and
turn only. The last edge is inserted after the long run of constants.
For the independent binary checks contract that run to one fresh vertex.
"""

from itertools import combinations, pairwise, product

from implication_pair_selection import solve_binary
from keeping_one_solution_by_deleting_a_single_pair_pattern import clause
from reading_one_bit_from_the_current_signed_pair_bank import (
    ZERO,
    Ban,
    documents,
    pack,
    pieces,
    run,
    satisfies,
)


def schedule(K):
    assert K >= 2
    p, labels, spans, [(P, a, b)] = pieces(K, K - 2)
    Q = 3 * K - 1
    d1, d2, u = p.site(), p.site(), p.site()
    p.assemble(labels, spans)
    p.edge((P, ZERO), (d1, a))
    p.edge((d1, b), (p.path[0], ZERO))
    p.edge((u, ZERO), (Q, ZERO))
    p.edge((Q, ZERO), (d2, a))
    p.edge((d2, ~b), (P, ZERO))
    assert p.turns == p.H - 1
    # The constant tail starts at p.first_const, visits p.used..p.H-1,
    # and then closes at u. Give the last ban separately.
    last = Ban(u, p.H - 1, None, (0, 1), (0, 1))
    order = [P, d1, *p.path, p.used, u, Q, d2]
    assert sorted(order) == list(range(p.used + 1))
    return p, order, last


def contract(p, h, last):
    # In a chain of positive implications, eliminating all internal
    # positions leaves exactly the implication between its endpoints.
    assert last.right == p.H - 1
    assert last.if_zero == last.if_one == (0, 1) and last.query is None
    return [*h, (p.first_const, p.used, 1, 0), (last.left, p.used, 0, 1)]


def signs_on_cycle(order, h):
    D = {(i, j): (x, y) for i, j, x, y in h}
    assert len(D) == len(order) == len(h)
    incoming, outgoing = {}, {}
    for i, j in pairwise([*order, order[0]]):
        if i < j:
            s, t = D.pop((i, j))
        else:
            t, s = D.pop((j, i))
        incoming[j] = t
        outgoing[i] = 1 ^ s
    assert not D
    (d,) = (i for i in order if incoming[i] != outgoing[i])
    return d, incoming


def four_and_force(h, d, lam):
    # Directly test the only nonforest step and the forced coordinate.
    n = len(h)

    def pin(i, v):
        return (i + 1) * (2 * v - 1)

    rows = [clause(*x) for x in h]
    u, v, _, _ = h[-1]
    for a, b in product(range(2), repeat=2):
        assert solve_binary(n, rows[:-1], [pin(u, a), pin(v, b)]) is not None
    assert solve_binary(n, rows, [pin(d, lam[d])]) is None


def extension(order, h, d, lam, z):
    # Produce a threshold in the order following d, choosing the
    # indicated value at the final free target. Only the verifier uses z.
    P, d1, Q, d2 = order[0], order[1], order[-2], order[-1]
    assert d in (d1, d2)
    w = [lam[i] for i in range(len(order))]
    w[d] ^= 1
    w[Q] = z
    if d == d1:
        w[P] ^= 1
        w[d2] ^= 1
    assert all((w[i], w[j]) != (x, y) for i, j, x, y in h)
    return w


def test(K):
    p, order, last = schedule(K)
    count, forced = 0, [0, 0]
    for s in product(product(range(2), repeat=2), repeat=K):
        n, F = documents(s)
        H, C = pack(n, F)
        history, cost = run(p, C)
        assert H == p.H and cost["trial"] == K - 2
        dead = pack(*documents(s, True))[1]
        assert run(p, dead) == (history, cost)
        h = contract(p, history, last)
        d, lam = signs_on_cycle(order, h)
        P = s[-2][0] ^ s[-2][1]
        assert d == (order[1] if P else order[-1])
        forced[P] += 1
        four_and_force(h, d, lam)
        for z in (0, 1):
            w = extension(order, h, d, lam, z)
            assert w[: n - 1] == [b for x, y in s for b in (x, y, x ^ y)][:-1]
            expected = z == (s[-1][0] ^ s[-1][1])
            assert satisfies(C, w) == satisfies(F, w) == expected
            assert not satisfies(dead, w)
        count += 1
    print(
        "targets",
        K,
        "full calls",
        H,
        "contracted",
        len(h),
        "switches",
        count,
        "forced",
        forced,
        "preclosure",
        cost,
        flush=True,
    )


def tiny():
    # Independently enumerate the entire six-cycle terminal family.
    masks = 0
    for a, b in product(range(2), repeat=2):
        # P, D1, buffer, U, Q, D2.
        ins = [0, a, 0, 0, 0, a]
        outs = [0, b, 0, 0, 0, 1 ^ b]
        worlds = list(product(range(2), repeat=6))

        def image(items, i, j):
            return {(w[i], w[j]) for w in items}

        for i in (0, 1, 5, 4, 3, 2):
            j = (i + 1) % 6
            assert len(image(worlds, i, j)) == 4
            worlds = [w for w in worlds if (w[i], w[j]) != (1 - outs[i], ins[j])]
        assert len(worlds) == 6
        assert all(len(image(worlds, i, j)) < 4 for i, j in combinations(range(6), 2))
        assert {w[4] for w in worlds if w[0] == (a ^ b) and w[2:4] == (0, 0)} == {0, 1}
        masks += 1
    print("six-cycle inputs", masks, flush=True)


if __name__ == "__main__":
    tiny()
    for k in range(2, 5):
        test(k)
