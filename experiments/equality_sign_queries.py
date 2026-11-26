"""Graphic paired bases for arbitrary clause formulas, and independent perfect-matching coefficients."""
from functools import cache
from itertools import product
from random import Random


def rank(columns):
    pivots = {}
    for vector in columns:
        while vector:
            leading = vector.bit_length() - 1
            if leading not in pivots:
                pivots[leading] = vector
                break
            vector ^= pivots[leading]
    return len(pivots)


def encode(clauses):
    variables = {}
    clause_positions = []
    signs = []
    for clause in clauses:
        positions = []
        for literal in clause:
            i = len(signs)
            signs.append(literal > 0)
            variables.setdefault(abs(literal), []).append(i)
            positions.append(i)
        clause_positions.append(positions)
    n = len(signs)
    pairs = [[None, None] for _ in range(n)]
    for sites in variables.values():
        for i, j in zip(sites, sites[1:] + sites[:1]):
            pairs[i][0] = (1 << i, 1 << j)
    for sites in clause_positions:
        for i, j in zip(sites, sites[1:] + sites[:1]):
            unit = 1 << (n+i)
            false = unit ^ (1 << (n+j))
            pairs[i][1] = (false, unit) if signs[i] else (unit, false)
    return pairs, variables


def mixed_pfaffian(pairs):
    n = len(pairs)
    candidates = [[] for _ in range(2*n)]
    for i in range(2*n):
        for j in range(i+1, 2*n):
            for color, (first, second) in enumerate(pairs):
                bit = 0
                for a, b in zip(first, second):
                    bit ^= ((a >> i) & (b >> j) & 1) ^ ((a >> j) & (b >> i) & 1)
                if bit:
                    candidates[i].append((1 << j, 1 << color))

    @cache
    def coefficient(rows, colors):
        if not rows:
            return int(not colors)
        low = rows & -rows
        result = 0
        for other, color in candidates[low.bit_length()-1]:
            if rows & other and colors & color:
                result ^= coefficient(rows ^ low ^ other, colors ^ color)
        return result

    return coefficient((1 << (2*n))-1, (1 << n)-1)


def check(clauses):
    pairs, variables = encode(clauses)
    n = len(pairs)
    all_columns = [c for options in pairs for pair in options for c in pair]
    assert all(c.bit_count() <= 2 for c in all_columns)
    assert all(sum(c >> i & 1 for c in all_columns) <= 3 for i in range(2*n))
    actual = 0
    for assignment in product(range(2), repeat=n):
        columns = [opts[b] for pair, b in zip(pairs, assignment) for opts in pair]
        size = rank(columns)
        values = {v: assignment[sites[0]] for v, sites in variables.items()}
        consistent = all(all(assignment[i] == values[v] for i in sites)
                         for v, sites in variables.items())
        satisfied = all(any(values[abs(t)] == (t > 0) for t in clause) for clause in clauses)
        assert (size == 2*n) == (consistent and satisfied)
        actual += (size == 2*n)
    assert mixed_pfaffian(pairs) == actual % 2
    return 1 << n


if __name__ == '__main__':
    cases = [[(1,)], [(1,), (-1,)], [(1,-1,1), (2,-1)], [(1,2,-3), (-2,3), (1,-1)]]
    rng = Random(1304)
    for _ in range(100):
        cases.append([tuple(rng.choice([-2,-1,1,2]) for _ in range(rng.randrange(1,4)))
                      for _ in range(rng.randrange(1,4))])
    print(f'{len(cases)} graphic matrices and mixed Pfaffians; '
          f'{sum(check(clauses) for clauses in cases)} complete column choices')
