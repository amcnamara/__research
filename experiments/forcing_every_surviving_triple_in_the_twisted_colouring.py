"""Exact tests for a false first choice in a cubic correspondence coloring.

Run with python3 and z3-solver. Z3 supplies candidate vectors only. No claim
of infeasibility in this file relies on a solver's negative answer.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import z3


RIGHT = (tuple(range(14)),
         (5, 4, 12, 13, 8, 9, 11, 2, 10, 6, 1, 0, 3, 7),
         (1, 0, 8, 10, 2, 6, 13, 4, 12, 3, 5, 9, 7, 11))
TWIST = 511452726696


def triples():
    return [(3*j + c,
             3*RIGHT[t][j] + ((2*t-c) % 3 if (TWIST >> (14*t+j)) & 1 else c),
             14*t+j)
            for t, j, c in product(range(3), range(14), range(3))]


def check_graph():
    edges = {(i, 14 + j) for layer in RIGHT for i, j in enumerate(layer)}
    assert len(edges) == 42
    for pair in combinations(range(28), 2):
        rest = set(range(28)).difference(pair)
        seen = {min(rest)}
        while True:
            old = len(seen)
            for x, y in edges:
                if x in rest and y in rest and (x in seen or y in seen):
                    seen.update((x, y))
            if len(seen) == old:
                break
        assert rest == seen


def tests(ts):
    assert len(ts) % 3 == 0
    q = len(ts) // 3
    rows = [[] for _ in ts]
    for i, triple in enumerate(ts):
        assert len(triple) == 3
        for a, point in enumerate(triple):
            assert 0 <= point < q
            rows[a*q + point].append(i)
    assert all(len(row) == 3 for row in rows)
    assert all(len({(t[a], t[b]) for t in ts}) == len(ts)
               for a, b in ((0, 1), (1, 2), (2, 0)))
    return rows


def covers(rows):
    # For each possible first triple, enumerate all continuations by branching
    # on the least populated unsatisfied test. A triple satisfies three tests.
    row_masks = [sum(1 << j for j in row) for row in rows]
    columns = [sum(1 << i for i, row in enumerate(rows) if j in row)
               for j in range(len(rows))]
    erase = [sum(1 << i for i, v in enumerate(columns) if v & col)
             for col in columns]

    @lru_cache(None)
    def solve(unmet, available):
        if not unmet:
            return 1
        possibilities = min((r & available for i, r in enumerate(row_masks)
                             if (unmet >> i) & 1), key=int.bit_count)
        count = 0
        while possibilities:
            bit = possibilities & -possibilities
            j = bit.bit_length() - 1
            assert columns[j] & unmet == columns[j]
            count += solve(unmet ^ columns[j], available & ~erase[j])
            possibilities ^= bit
        return count

    all_bits = (1 << len(rows)) - 1
    return tuple(solve(all_bits ^ columns[j], all_bits & ~erase[j])
                 for j in rows[2*len(rows)//3])


def tile(ts):
    # Delete row 0 of a K3,3 at every vertex. The missing row supplies
    # the three old incidences. Use the Latin square (r+j) mod 3.
    maps = {}
    for idx, (a, b, e) in enumerate(ts):
        for side, c in enumerate((a, b)):
            maps[side, c//3, e//14, c % 3] = idx
    copy = list(range(len(ts)))
    expanded = [(3*(5*(a//3)+2+e//14)+a % 3,
                 3*(5*(b//3)+2+e//14)+b % 3, e)
                for a, b, e in ts]
    for side, vertex, r, j in product(range(2), range(14), (1, 2), range(3)):
        edge = len(expanded)//3
        for c in range(3):
            internal = 3*(5*vertex+r-1)+c
            external = 3*(5*vertex+2+j)+c
            a, b = (external, internal) if side == 0 else (internal, external)
            expanded.append((a, b, edge))
            copy.append(maps[side, vertex, (r+j) % 3, c])
    return tests(expanded), copy


def certify(rows, live):
    n = len(rows)
    # Seek a positive rational vector and a signed integer vector for each
    # singleton, with integer support contained in the positive coordinates.
    real, integer = z3.Solver(), z3.Solver()
    x = [z3.Real(f"x{i}") for i in range(n)]
    z = [z3.Int(f"z{i}") for i in range(n)]
    for solver, variables in ((real, x), (integer, z)):
        solver.add(*[sum(variables[i] for i in row) == 1 for row in rows])
        solver.add(*[v == 0 for i, v in enumerate(variables) if i not in live])
    real.add(*[v >= 0 for v in x])
    for j in sorted(live):
        support = set()
        total = [Fraction(0) for _ in rows]
        count = 0
        real.push()
        real.add(x[j] == 1)
        while real.check() == z3.sat:
            model = real.model()
            total = [a + model[v].as_fraction() for a, v in zip(total, x)]
            count += 1
            support = {i for i, a in enumerate(total) if a > 0}
            if support == live:
                break
            real.add(sum(x[i] for i in sorted(live - support)) > 0)
        real.pop()
        assert count and integer.check(z[j] == 1,
            *[z[i] == 0 for i in sorted(live - support)]) == z3.sat
        rational = [a / count for a in total]
        solution = integer.model()
        signed = [solution[v].as_long() for v in z]
        assert rational[1] == signed[1] == rational[j] == signed[j] == 1
        assert all(0 <= r <= 1 and (i in live or r == 0) and
                   (r > 0 or v == 0) and (r < 1 or v == 1)
                   for i, (r, v) in enumerate(zip(rational, signed)))
        for row in rows:
            assert sum(rational[i] for i in row) == sum(signed[i] for i in row) == 1
        yield j, rational, signed


def main():
    check_graph()
    ts = triples()
    rows = tests(ts)
    assert covers(rows) == (13, 0, 22)
    live = {i for i, t in enumerate(ts)
            if i == 1 or all(a != b for a, b in zip(t, ts[1]))}
    assert len(live) == 120
    live.remove(30)
    larger, copy = tile(ts)
    original = {tuple(sorted(r)) for r in rows}
    assert all(tuple(sorted(copy[i] for i in row)) in original for row in larger)
    seen = set()
    for j, rational, signed in certify(rows, live):
        seen.add(j)
        for row in larger:
            assert sum(rational[copy[i]] for i in row) == 1
            assert sum(signed[copy[i]] for i in row) == 1
    assert seen == live
    print("42 per shore, covers by first color 13/0/22")
    print("119 supported singletons pass both exact equations")
    print("210 per expanded shore,", sum(j in seen for j in copy),
          "supported copies with the same paired certificates")


if __name__ == "__main__":
    main()
