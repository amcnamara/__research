"""Single fixed core versus all moving projections of two public matrices."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import numpy as np
from a_unique_cover_after_deterministic_expansion import Unique, pilot
from check_binary_pin_degree_on_a_fixed_prime_thirteen_host import graph
from one_pair_of_signed_demand_matrices_for_every_formula_size import Support
from visible_clauses_on_two_fixed_demand_matrices import (
    Public,
    clean,
    forced,
    reduce_rows,
)


def holes_and_switch():
    rows = graph()[0]
    primary = Public(20)
    mask = primary.mask(rows)
    assert len(rows) == mask.bit_count() == 65
    rng = Random(1523)
    for iteration in range(10):
        names = list(range(2, 21))
        signs = [1] * 21
        if iteration:
            rng.shuffle(names)
            signs = [rng.choice([-1, 1]) for _ in signs]
            signs[1] = (-1) ** iteration
        perm = [0, 1, *names]
        shuffled = [
            tuple(perm[abs(t)] * signs[abs(t)] * (1 if t > 0 else -1) for t in c) for c in rows
        ]
        b, answers = forced(primary, primary.mask(shuffled), 0)
        assert b == int(signs[1] < 0)
        code, word = answers[b]
        assert code == "live"
        assert all(word[perm[i] - 1] == int(signs[i] < 0) for i in range(1, 21))
        assert all(any(word[abs(t) - 1] == int(t > 0) for t in c) for c in shuffled)
        code, (requests, bins) = answers[1 - b]
        assert code == "empty" and (len(requests), len(bins)) == (4, 3)
        assert set().union(*requests) == set().union(*bins)
    for i in range(20):
        b, _ = forced(primary, mask, i, (0,) * i)
        assert b == 0
    rhs = primary.trial(mask, 0, 1)
    good = primary.trial(mask, 0, 0)
    assert all(primary.project(good, (0,) * 20))
    assert Counter(
        (q, j) for q in rhs for j, (x, y) in enumerate(zip(rhs[q], good[q])) if x != y
    ) == {(3, 0): 1, (5, 0): 1}
    # Exhibit a word violating just one of each of the mandatory clauses.
    witnesses = {}
    for p in range(4):
        for y in (0, 1):
            x = [1] + [0] * 19
            for i, j in enumerate(k for k in range(4) if k != p):
                x[3 * j + i + 1] = 1
                x[13 + j] = int(i != 0)
            x[13 + p] = y
            witnesses[(-1, 2 + 3 * p, 14 + p) if not y else (-14 - p, 3 + 3 * p, 4 + 3 * p)] = x
    for p, r in combinations(range(4), 2):
        for h in range(3):
            x = [1] + [0] * 19
            other = iter(i for i in range(3) if i != h)
            for i in range(4):
                slot = h if i in (p, r) else next(other)
                x[3 * i + slot + 1] = 1
                x[13 + i] = int(slot != 0)
            witnesses[(-2 - 3 * p - h, -2 - 3 * r - h, 18)] = x
    for u, v in product((0, 1), repeat=2):
        witnesses[(-18, 19 * (-1) ** u, 20 * (-1) ** v)] = [1] + [1, 0, 0] * 4 + [0] * 4 + [1, u, v]
    assert len(witnesses) == 30
    small = set(map(clean, witnesses))
    reduced, pin = reduce_rows(small, {1: 1})
    assert pin == {1: 1, 18: 0}
    triples = [tuple(range(i, i + 3)) for i in range(2, 14, 3)]
    for y, (a, b, c) in enumerate(triples, 14):
        assert {a, y} in reduced and {-y, b, c} in reduced
    for h in zip(*triples):
        assert all({-i, -j} in reduced for i, j in combinations(h, 2))
    for c, x in witnesses.items():
        j = primary.order[clean(c)]
        assert (mask >> j) & 1
        assert [r for r in rows if not any(x[abs(t) - 1] == int(t > 0) for t in r)] == [c]
        old = primary.project(rhs, x)
        assert [i for i, t in enumerate(old) if t == 0] == [260 + j]
        changed = primary.trial(mask ^ (1 << j), 0, 1)
        assert [
            i for q in (3, 5) for i, (b, d) in enumerate(zip(rhs[q], changed[q])) if b != d
        ] == [20 + j]
        assert all(primary.project(changed, x))
    print(
        "Public",
        primary.d - 20,
        primary.d,
        "10 signed choices, 20 prefixes, 4>3, unique core",
        len(small),
        "of",
        len(rows),
    )


def independent_menus(p, q):
    # Enumerate directly in each field. Group ordered pairs of columns by
    # their joint image on the linear part (independent of every offset).
    xs = np.array(list(product(range(q), repeat=3)))
    v = [p.project(p.trial(0, 0, 0), x) for x in xs]
    data = (np.array(v) - np.array(v[0])) % q
    menus = defaultdict(list)
    for i, j in combinations(range(p.d), 2):
        key = sum(1 << v for v in set(map(int, data[:, i] * q + data[:, j])))
        menus[key].append((i, j))
    return {
        k: (np.array(t), np.array([(k >> i) & 1 for i in range(q * q)])) for k, t in menus.items()
    }


def moving():
    p = Public(3)
    h = Support.small(3)
    assert h.clauses == p.clauses
    menus = {q: independent_menus(p, q) for q in (3, 5)}
    stats = Counter()
    for a, b in product(range(256), (0, 1)):
        rhs = p.trial(a, 0, b)
        for q in (3, 5):
            old = h.input(a)
            assert sorted(zip(old.left[q], old.right(q, 0, b))) == sorted(
                (tuple(c.get(i, 0) for i in range(p.d)), x) for c, x in zip(p.left[q], rhs[q])
            )
        shifted = np.array(p.project(rhs, [0] * 3))
        x = (b, 0, 0)
        word = p.project(rhs, x)
        assert tuple(word) == h.unamplified(a, x, 0, b)
        # One consistent word passes all pair projections even if no solution.
        trial = word.copy()
        for j in range(4):
            i, k = 39 + j, 39 + 7 - j
            t = next(t for t in range(15) if (shifted[i] + t) % 15 and (shifted[k] - t) % 15)
            trial[i] = (shifted[i] + t) % 15
            trial[k] = (shifted[k] - t) % 15
        assert all(trial)
        diff = trial - shifted
        for q in (3, 5):
            for t, ok in menus[q].values():
                assert ok[q * (diff[t[:, 0]] % q) + diff[t[:, 1]] % q].all()
        origins = [p.project(rhs, (b, u, v)) for u, v in product((0, 1), repeat=2)]
        live = [x for x in origins if all(x)]
        eligible = forced(p, a, 0)[0]
        if eligible is not None:
            assert bool(live) == (eligible == b)
        stats[len(live)] += 1
        for original in origins:
            for delta in range(15):
                # Three-slot equalities force a single error across the
                # sign cube. Test every remaining error against the antipode.
                c = [(y + delta) % 15 for y in original[39:47]]
                survives = all(
                    (c[j] + c[7 - j] - shifted[39 + j] - shifted[46 - j]) % 15 == 0
                    for j in range(4)
                )
                assert survives == (delta == 0)
    assert stats == {0: 32, 1: 128, 2: 192, 3: 128, 4: 32}
    assert forced(p, 255, 0)[0] is None and forced(p, 0, 0)[0] is None
    # Remove the known-good pin. The public test must not use any partial
    # assignment whose answer depends on a malformed offset.
    bad = p.trial(0, 0, 0)
    bad[3] = (0, *bad[3][1:])
    try:
        p.decode(bad)
    except ValueError:
        pass
    else:
        raise AssertionError("malformed control")
    print(
        "Moving",
        sorted(stats.items()),
        "joint pair memberships",
        2 * 512 * 1225,
        "sign tests",
        512 * 4 * 15,
    )


def parity_control(k):
    """Semantic transfer from d56cef8de before mixing. Charge all fan-in two XORs."""
    from choosing_a_parity_branch_on_mixed_pigeonhole_guards import holes

    size, F = holes(k)
    # Move the parity query to public name 1. Keep the remaining leaves in
    # their public column-major order and use three forced zero names.
    pad = size + 1
    gates = []
    clauses = [
        tuple(-i if b else i for i, b in zip(range(pad, pad + 3), bits))
        for bits in product((0, 1), repeat=3)
        if any(bits)
    ]

    def xor(x, y):
        z = pad + 3 + len(gates)
        gates.append((x, y))
        for a, b in product((0, 1), repeat=2):
            clauses.append((-x if a else x, -y if b else y, z if a ^ b else -z))
        return z

    columns = [tuple(range(2 + j * (k + 1), 2 + (j + 1) * (k + 1))) for j in range(k)]
    for C in columns:
        suffix = C[-1]
        for i in reversed(range(k)):
            clauses.append((-C[i], -suffix, pad))
            if i:
                suffix = xor(C[i], suffix)
    for i, r in enumerate(zip(*columns)):
        t = r[0]
        for leaf in r[1:]:
            t = xor(t, leaf)
        if i < k:
            clauses.append((t, pad, pad + 1))
        else:
            clauses.extend(((t, -1, pad), (-t, 1, pad)))

    n = size + 3 + len(gates)
    assert n == 3 * k * k + 3 and len(clauses) == 9 * k * k - 3 * k + 5
    p = Public(n)
    m = p.mask(clauses)
    assert m.bit_count() == len(clauses)
    for mark in [0, 1]:
        rows, pins = p.decode(p.trial(m, 0, mark))
        assert set(rows) == set(map(clean, clauses)) and pins == {1: mark}
    totals = [0, 0]
    for mask in range(1 << size):
        x = [0, (mask >> (size - 1)) & 1, *[(mask >> j) & 1 for j in range(size - 1)], 0, 0, 0]
        for i, j in gates:
            x.append(x[i] ^ x[j])
        live = all(sum(mask & a == a for a in eq) % 2 == 0 for eq in F)
        assert live == all(any(x[abs(t)] == int(t > 0) for t in c) for c in clauses)
        if live:
            assert all(p.project(p.trial(m, 0, x[1]), x[1:]))
            totals[x[1]] += 1
    assert totals == [2 if k == 2 else 6, 0]
    print("Unmixed", k, n, "gates", len(gates), "clauses", len(clauses), "masks", 1 << size, totals)


def private():
    # The two possible actual affine layouts occur at d=2, old nullity 1.
    h = Unique(*pilot(32600), {q: [(0, 1)] for q in (3, 5)}, 2, homogeneous=False)
    for block in range(2):
        c = {q: h.local[q][block] for q in (3, 5)}
        for q, L in c.items():
            # Intervene only by a norm row or one private digit. For
            # every position and adjustment, one of these responses works.
            mv = L.U[2:].copy()
            blanks = np.flatnonzero(~mv.any(axis=0))
            assert set(blanks) <= set(L.groups.ravel())
            extra = np.zeros(h.B, dtype=int)
            extra[L.groups] = np.arange(1, q)
            mv = np.vstack([mv, extra])
            direction = mv[mv.argmax(axis=0), np.arange(h.B)]
            assert direction.min() > 0
            for target in range(q):
                diff = (target - L.U[1]) % q
                a = (diff * direction ** (q - 2)) % q
                assert ((L.U[1] + a * direction) % q == target).all()
            # Check the actual private responses at a pilot column and
            # on an exceptional column when one exists.
            for i in [0, *blanks[:1]]:
                v = (
                    L.U[1]
                    + mv[mv[:, i].argmax()] * pow(int(direction[i]), -1, q) * (1 - int(L.U[1, i]))
                ) % q
                assert v[i] == 1 and tuple(L.read(v)[:2]) == (0, 1)
        for w in range(15):
            arrays = [(w * L.U[0] + L.U[1]) % q for q, L in c.items()]
            assert bool(np.all(arrays[0] | arrays[1])) == (w != 0)
        print(
            "Private",
            block,
            "width",
            h.B,
            "both fields, all singleton corrections, reserves",
            h.counts[block],
        )


if __name__ == "__main__":
    holes_and_switch()
    moving()
    parity_control(2)
    parity_control(3)
    private()
