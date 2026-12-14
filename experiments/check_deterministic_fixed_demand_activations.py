"""Check both amplified fixed matrices on every three-variable activation."""

from collections import Counter
from itertools import combinations, product

import numpy as np
from fixed_demand_activations_without_a_random_draw import (
    PRIMES,
    Fixed,
    Short,
    short_spaces,
)
from joint_cover_on_reindexed_demand_checks import basis
from one_pair_of_signed_demand_matrices_for_every_formula_size import Printed


def clauses(host, bits):
    return tuple(sum(bits[abs(z) - 1] == (z > 0) for z in clause) for clause in host.clauses)


def all_histories(host):
    # Direct old-arm points, compared after expanding actual simultaneous residuals.
    xs = tuple(product(range(2), repeat=3))
    counts = Counter()
    c = np.array([clauses(host, x) for x in xs])
    assert np.array_equal(c == 0, np.eye(8, dtype=bool))
    for mask in range(256):
        p = host.input(mask)
        valid = ~np.array([(mask >> j) & 1 for j in range(8)], dtype=bool)
        for i in range(3):
            for prefix in product((0, 1), repeat=i):
                feasible = 0
                for b in (0, 1):
                    old = np.array([host.unamplified(mask, x, i, b, fixed=prefix) for x in xs])
                    for q in PRIMES:
                        y = np.array(p.right(q, i, b, fixed=prefix))
                        assert not np.any((old @ np.array(p.left[q]).T - y) % q)
                    got = np.all(old % 15 != 0, axis=1)
                    assert np.array_equal(
                        got, valid & np.array([x[: i + 1] == prefix + (b,) for x in xs])
                    )
                    feasible += int(np.any(got))
                counts[feasible] += 1
    assert counts == {0: 289, 1: 734, 2: 769}
    print("histories", counts, flush=True)


def quotient(f):
    p = f.host
    for q, t in f.arms.items():
        directions = [47, 48, 49, *range(39, 47)]
        seen = []
        for i, r in enumerate(t.cross()):
            vals = [0] * 50
            for j, x in r.items():
                vals[j // t.B] += x
            assert tuple(a % q for a in vals) == p.blank.left[q][i]
            seen.append([vals[k] % q for k in directions])
        assert np.array_equal(np.array(seen) % q, np.eye(47, 11, dtype=int))
        assert len(basis(q, p.blank.left[q], 50)) == 3
        rank = len(seen)
        count = 0
        for b, num in ((t.lower, 3), (t.upper, 47)):
            # Each row has a private nonpivot coordinate outside the selected
            # tail pivots, also for the reserve sum when present.
            piv = set(b.columns)
            free = set()
            for r in b.rows(0):
                if not r:
                    continue
                assert sum(r.values()) % q == 0
                non = set(r) - piv
                assert non and not (non & free)
                free.update(non)
                count += 1
                rank += num
            assert len(free) + len(piv) == t.B
        assert rank == 99 * t.length // 100
        print("prime", q, "shape", rank, t.length, "local rows tested", count, flush=True)
        for mask, x in ((251, (0, 1, 0)), (223, (1, 0, 1))):
            for i in (0, 2):
                b = x[i]
                old = p.unamplified(mask, x, i, b, fixed=x[:i])
                assert all(old)
                w = t.lift(old)
                result = t.decode(w, p.input(mask).right(q, i, b, fixed=x[:i]))
                assert result == [z % q for z in old]
                assert all(
                    sum(int(w[j]) * v for j, v in r.items()) % q == y
                    for r, y in zip(
                        t.cross(), p.input(mask).right(q, i, b, fixed=x[:i]), strict=True
                    )
                )
                # Add independent active perturbations at every position.
                for z, row in enumerate(w.reshape(t.d, t.B)):
                    local = t.local[z]
                    signs = 1 + np.arange(1, len(local.table)) % (q - 1)
                    row += signs @ local.table[1:]
                    if local.cut:
                        row[0] += 1
                        row[local.cut - 1] -= 1
                assert t.decode(w, p.input(mask).right(q, i, b, fixed=x[:i])) == result
                assert np.count_nonzero(
                    (np.array(f.targets(q, mask, i, b, x[:i])) - f.targets(q, 255, i, b, x[:i])) % q
                ) == (q == 3)
        for pos in range(11):
            edits = [0, 1] if pos < 3 else [None]
            for b in edits:
                if b is None:
                    y = f.targets(q, 1 << (pos - 3))
                    delta = -10
                else:
                    y = f.targets(q, 0, pos, b)
                    delta = 5 + b
                change = np.array(y) - np.array(f.targets(q, 0))
                assert change[pos] % q == delta % q
                assert np.count_nonzero(change % q) == int(delta % q != 0)


def masks(f):
    # On the exact numbered prefix, every single parameter can be flipped
    # without changing the order or absolute names of any other clause.
    first, cursor = f.switches()
    print("first signed parameter and its row", first, cursor, flush=True)
    for balanced in (False, True):

        def compare(mask, i, fixed, k, balanced=balanced):
            params, rows = f.suffix(first, mask, i, fixed, balanced)
            number = 0
            for p, (v, b) in enumerate(params):
                if p == k:
                    number = v
                    break
            return np.array(rows), number

        def check(a, b, changes, balanced=balanced):
            assert np.array_equal(abs(a), abs(b))
            assert (
                np.count_nonzero(a != b)
                == np.count_nonzero(np.any(a != b, axis=1))
                == changes * (4 if balanced else 1)
            )
            if balanced:
                for r in (1, 2):

                    def count(table, r=r):
                        return Counter(
                            tuple(sorted(x)) for row in table for x in combinations(row, r)
                        )

                    assert count(a) == count(b)

        old, _ = compare(0, None, (), 0)
        for j in range(8):
            new, z = compare(1 << j, None, (), 9 + j)
            assert np.all(abs(old[old != new]) == z)
            check(old, new, 1)
        for i in range(3):
            live, _ = compare(0, i, (), 3 * i)
            check(old, live, 1)
            for prefix in product(range(2), repeat=i):
                live, _ = compare(0, i, prefix, 3 * i)
                for b in range(2):
                    later, _ = compare(0, i + 1 if i < 2 else None, prefix + (b,), 3 * i)
                    check(live, later, 2 + (i < 2))
        # Compare the same generator on the exact small base print, without
        # supplying any signed-header rows.
        p = Printed(f.host, 251, 2, fixed=(0, 1), mode="balanced" if balanced else "single")
        idx = min(min(r) for r in p.pin_rows.values())
        params, rows = f.suffix(min(p.pins), 251, 2, (0, 1), balanced)
        assert params == tuple(p.pins.items()) and p.header[idx : idx + len(rows)] == list(rows)
        begin = p.last + 1 + sum(len(links) for _, _, links in p.packets)
        assert begin == min(p.pins) and idx == 10 + (begin - p.last - 1) + (begin - p.last - 1) % 2
        print("suffix", len(params), len(rows), "edits", 4 if balanced else 1, flush=True)


def hostile(p):
    spaces = short_spaces(p.blank.size)
    for a, b in product(product(range(3), repeat=2), product(range(5), repeat=2)):
        assert np.any((a @ spaces[3][:2, :24] % 3 == 0) & (b @ spaces[5][:2, :24] % 5 == 0))
    for q, G in spaces.items():
        assert np.all(np.any(G[:16, :], axis=0))
        # Change only block 39. On every exclusion block the unaltered
        # constant is independent modulo the local generators, so no old
        # linear direction is absorbed. Every exclusion stays in place.
        changed = G.copy()
        changed[-1] = 1
        assert np.array_equal(changed[:16], G[:16])
        assert len(basis(q, changed[:, :60].T, 32)) == 0
        old_linear = np.array(basis(q, p.blank.left[q], 50))
        assert len(basis(q, old_linear[:, :39].T, 3)) == 0
        assert len(basis(q, np.vstack([G[:, :60], np.ones(60, dtype=int)]).T, 33)) == 0
        try:
            Short(q, changed, 50, p.blank.left[q], 3)
        except ValueError as e:
            assert "constant" in str(e)
        else:
            raise AssertionError("accepted a constant direction")
        # On input 255, setting every variable to zero loses exactly
        # the all-positive clause. It is block 39, with a full noise space.
        old = p.unamplified(255, (0, 0, 0), 0, 0)
        assert [j for j, y in enumerate(old) if not y] == [39]
        assert all(changed[-1] % q != 0)
        words = {r: np.repeat(np.array(old) % r, G.shape[1]).reshape(50, -1) for r in PRIMES}
        words[q][39] += changed[-1]
        assert not np.any((words[3] == 0) & (words[5] == 0))
        print("erased activation at block", 39, "would admit the false mask at", q)


if __name__ == "__main__":
    for kind in ("short", "scaled"):
        f = Fixed.create(3, kind)
        if kind == "short":
            hostile(f.host)
            all_histories(f.host)
        quotient(f)
        masks(f)
