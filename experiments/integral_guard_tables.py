"""Exact integer projections and binary closest words in the averaged guard metric."""

from collections import Counter
from itertools import product

from averaged_guard_metrics import ATOMS, CHARGE, EDGES, SCOPES, frame


# A local atom is indexed by its three site bits, least significant site first.
SCOPES4 = ((0, 1, 3), (2, 3, 4), (2, 4, 5), (2, 5, 3))
PRIVATE = ((0, 2), (1, 2), (1, 2), (1, 2))


def local_pattern(word, scope):
    return sum(((word >> site) & 1) << j for j, site in enumerate(scope))


def forbidden(old):
    # The first three word bits are the false literal values of the source.
    a, b, c = (old >> j & 1 for j in range(3))
    return (a + 2*b, c + 2, c + 2, c + 6)


def signed_repair(raw, bad, axes):
    table = [0]*8
    if raw != bad:
        table[raw] = 1
    else:
        i, j = (1 << site for site in axes)
        table[raw ^ i] = table[raw ^ j] = 1
        table[raw ^ i ^ j] = -1
    return table


def character(table, positions):
    return sum(v*(-1)**((a & positions).bit_count() % 2) for a, v in enumerate(table))


def moments(table, scope):
    out = {}
    for subset in range(8):
        support = sum(1 << site for j, site in enumerate(scope) if subset >> j & 1)
        out[support] = sum(v for a, v in enumerate(table) if a & subset == subset)
    return out


def verify_repairs():
    verified = 0
    for old in range(8):
        best = [4]*8
        for word in range(64):
            shared, signs = {}, {}
            losses = 0
            for scope, bad, private in zip(SCOPES4, forbidden(old), PRIVATE):
                raw = local_pattern(word, scope)
                losses += raw == bad
                row = signed_repair(raw, bad, private)
                assert row[bad] == 0 and sum(row) == 1
                assert sum(v*v for v in row) == sum(v%2 for v in row) == 1+2*(raw == bad)
                for s, value in moments(row, scope).items():
                    assert shared.setdefault(s, value) == value
                for subset in range(8):
                    support = sum(1 << site for j, site in enumerate(scope) if subset >> j & 1)
                    value = character(row, subset)
                    assert signs.setdefault(support, value) == value
            assert sum(y*y-1 for y in signs.values()) == 16*losses
            assert all(shared[1 << j] == (word >> j & 1) for j in range(6))
            best[word % 8] = min(best[word % 8], losses)
            verified += 1
        assert best == [int(w == old) for w in range(8)]
    return verified


def native_frame():
    count = 0
    for g in range(-8, 9):
        sums = []
        edge_values = {}
        for v, atoms in enumerate(ATOMS):
            vals = [g*sum(frame(v, 1 << a)) for a in range(len(atoms))]
            assert sum(vals) == 4*g
            assert all(x % 4 == 0 for x in vals) == (CHARGE[v] == 0 or g % 2 == 0)
            counts = [sum(x*w[j] for w, x in zip(atoms, vals)) for j in range(3)]
            for e, num in zip(SCOPES[v], counts):
                assert edge_values.setdefault(e, num) == num == 0
            sums.append(vals)
            count += len(vals)
        assert len(edge_values) == len(EDGES)
    # The parity identity does not rely on the explicit all-plus extension.
    for v, atoms in enumerate(ATOMS):
        for vals in product(range(-2, 3), repeat=4):
            incidence_sum = sum(sum(a)*x for a, x in zip(atoms, vals))
            assert (incidence_sum - CHARGE[v]*sum(vals)) % 2 == 0
            count += 1
    return count


def all_solutions(equations):
    """One affine particular word followed by independent binary directions."""
    basis = {}
    for mask, rhs in equations:
        while mask:
            pivot = mask.bit_length()-1
            if pivot not in basis:
                basis[pivot] = (mask, rhs)
                break
            m, r = basis[pivot]
            mask, rhs = mask ^ m, rhs ^ r
        else:
            assert not rhs

    def complete(seed, homogeneous):
        for i, (row, rhs) in sorted(basis.items()):
            bit = ((row & seed).bit_count() % 2) ^ (0 if homogeneous else rhs)
            seed |= bit << i
        return seed

    free = [i for i in range(32) if i not in basis]
    return complete(0, False), [complete(1 << i, True) for i in free]


def flags_moment_columns():
    first, equations = {}, []
    for k, scope in enumerate(SCOPES4):
        for subset in range(8):
            key = sum(1 << site for j, site in enumerate(scope) if subset >> j & 1)
            mask = sum(1 << (8*k+a) for a in range(8) if a & subset == subset)
            if key in first:
                equations.append((mask ^ first[key], 0))
            else:
                first[key] = mask
    equations.append((first[0], 1))
    return first, equations


def lift_moments(word, columns, bad):
    chosen = {s:(word & row).bit_count() % 2 for s, row in columns.items()}
    for k, scope in enumerate(SCOPES4):
        z = [chosen[sum(1 << site for j, site in enumerate(scope) if t >> j & 1)]
             for t in range(8)]
        row = [sum((-1)**((a ^ t).bit_count()) * z[t] for t in range(8) if a & t == a)
               for a in range(8)]
        assert sum(row) == 1 and row[bad[k]] % 2 == 0
        assert all(v % 2 == (word >> (8*k+a) & 1) for a, v in enumerate(row))
        assert all(chosen[s] == v for s, v in moments(row, scope).items())


def direct_binary_optima():
    columns, equations = flags_moment_columns()
    tables = []
    words_checked = lift_checks = 0
    for old in range(8):
        bad = forbidden(old)
        checks = equations + [(1 << (8*k+a), 0) for k, a in enumerate(bad)]
        base, directions = all_solutions(checks)
        outcomes, costs = Counter(), {}
        word = base
        for index in range(1 << len(directions)):
            if index:
                word ^= directions[(index & -index).bit_length()-1]
            raw = sum(((word & columns[1 << i]).bit_count() % 2) << i for i in range(6))
            # Different source clauses share the old singleton bits and the
            # pair {a,b} of their first triples, but no other degree-two data.
            key = (raw % 8, (word & columns[3]).bit_count() % 2)
            cost = word.bit_count()
            costs[key] = min(cost, costs.get(key, cost))
            outcomes[cost] += 1
            if index % 431 == 0:
                lift_moments(word, columns, bad)
                lift_checks += 1
            words_checked += 1
        assert len(costs) == 16
        assert min(costs.values()) == 4
        assert 16*outcomes[4] <= sum(outcomes.values())
        for k, private in enumerate(PRIVATE):
            axis = next(i for i in range(3) if i not in private)
            switch = sum(1 << (8*k+a) for a in range(8) if (a ^ bad[k]) >> axis & 1)
            assert switch.bit_count() == 4
            assert all((switch & row).bit_count() % 2 == 0 for row, _ in checks)
        tables.append(costs)
    # Test every subset of the eight possible clauses on one common triple,
    # including the unsatisfiable formula and every possible unique witness.
    for active in range(1, 256):
        selected = [cost for i, cost in enumerate(tables) if active >> i & 1]
        combined = min(sum(cost[key] for cost in selected) for key in tables[0])
        assert combined == 4*len(selected) + 2*int(active == 255)
    return words_checked, lift_checks, 255


if __name__ == '__main__':
    print('Fixed raw assignments, exact shared moments and Gram excess:', verify_repairs())
    print('Private-frame and signed parity controls:', native_frame())
    print('Binary projected words, integer lifts, combined input optima:', direct_binary_optima())
