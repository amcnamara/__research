"""Check every ten-name activation with independent SAT bitsets and both signs."""

from collections import Counter
from itertools import combinations, product
from math import comb

from two_controls_on_a_dense_permission_cube import Cube, Grouped, exchange
from visible_clauses_on_two_fixed_demand_matrices import Public


def actual_masks(cube):
    universe = (1 << (1 << cube.n)) - 1
    good = {}
    for i in range(1, cube.n + 1):
        good[i] = sum(1 << a for a in range(1 << cube.n) if (a >> (i - 1)) & 1)
        good[-i] = universe ^ good[i]

    def clause(v):
        a, b, c = v
        return good[a] | good[b] | good[c]

    bit = good[1 if cube.target else -1]
    core = universe
    for row in cube.core:
        core &= clause(row)
    table = [core]
    for row in cube.owners:
        accept = clause(row)
        table += [w & accept for w in table]
    return table, bit


def physical(p, cube, table, sign):
    raw = p.mask(cube.core)
    head = p.trial(raw, 0, sign)
    addresses = []
    for clause in cube.owners:
        rhs = p.trial(raw | p.mask([clause]), 0, sign)
        assert head[5] == rhs[5]
        changes = [i for i, (x, y) in enumerate(zip(head[3], rhs[3], strict=True)) if x != y]
        assert changes == [cube.n + p.order[clause]]
        addresses.extend(changes)
    assert len(set(addresses)) == len(cube.owners)
    probes = {0, cube.stop, cube.split, 2 * cube.split - 1}
    for signed in (False, True):
        x, y = (cube.rejection(j, signed) for j in (0, 1))
        a, b = exchange(x, y)
        probes.update((x, y, a, b, a | cube.stop, b | cube.stop))
    total = 0
    for m in sorted(probes):
        rows = cube.formula(m)
        for v in (0, 1):
            rhs = p.trial(p.mask(rows), 0, v)
            literal, pins = p.decode(rhs)
            assert set(literal) == set(rows) and pins == {1: v}
            words = [a for a in range(1 << cube.n) if a & 1 == v and table[m] >> a & 1]
            # Score a satisfying word whenever possible, plus two fixed challenges.
            for a in set([v, (1 << cube.n) - 2 + v] + words[:1]):
                w = [(a >> j) & 1 for j in range(cube.n)]
                assert all(p.project(rhs, w)) == bool(table[m] >> a & 1)
                total += 1
    print("offsets, sample activations, projected words", len(addresses), len(probes), total)


def ten(p, sign):
    cube = Cube(2, sign)
    table, bit = actual_masks(cube)
    oracle = [(bool(w & bit), bool(w & ~bit)) for w in table]
    assert len(oracle) == 2**18 and all(out == cube.outcomes(m) for m, out in enumerate(oracle))
    print("target", sign, "SAT pairs", sorted(Counter(oracle).items()))
    physical(p, cube, table, sign)
    for signed in (False, True):
        n = cube.t if signed else cube.r - 1
        reject = [cube.rejection(i, signed) for i in range(1 << n)]
        assert all(oracle[j] == (False, True) for j in reject)
        changes = 0
        for x, y in combinations(reject, 2):
            a, b = exchange(x, y)
            assert ((a | b), (a & b)) == ((x | y), (x & y))
            assert oracle[a] == oracle[b] == (True, not signed)
            assert oracle[a | cube.stop] == oracle[b | cube.stop] == (True, False)
            changes += 1
        assert changes == comb(1 << n, 2)
        print("signed", signed, "exchanges", changes)
        for h in sorted({0, 1, n - 1}):
            solver = Grouped(cube, h, signed)
            hidden, rows = solver.cost()
            assert hidden == h and rows <= (h + 1) * 2 ** ((n + h) // (h + 1))
            assert sum(comb(rows, i) for i in range(1, h + 2)) >= 1 << n
            # Check the precise convention on both flexible and empty inputs.
            for m, (target, sibling) in enumerate(oracle):
                assert (solver.solve(m) is not None) == ((not sibling) if signed else target)
            print("hidden,rows", h, rows)


def three_lists():
    # Exercise all cells of a larger chain on singleton target choices.
    cases = 0
    for sign in (0, 1):
        cube = Cube(3, sign)
        p = Public(cube.n)
        both = (1 << (2 * cube.r)) - 1
        for i, j, k in product(range(3), repeat=3):
            cell = (i * 3 + j) * 3 + k
            m = (both ^ (3 << (2 * cell))) | cube.stop
            rows = cube.formula(m)
            rhs = p.trial(p.mask(rows), 0, sign)
            word = [sign, 0] + [int(r == v) for v in (i, i, j, k) for r in range(3)]
            word += [int(v != 0) for v in (i, j, k)]
            assert all(p.project(rhs, word))
            for variant in (0, 1):
                bound = m | (1 << (2 * cell + variant))
                assert not all(p.project(p.trial(p.mask(cube.formula(bound)), 0, sign), word))
            cases += 1
    print("three-list signed cells", cases)


if __name__ == "__main__":
    p = Public(10)
    for sign in (0, 1):
        ten(p, sign)
    three_lists()
