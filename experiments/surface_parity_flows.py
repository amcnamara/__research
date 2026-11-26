"""Check the planar cardinality gadget and the polynomial-degree optimum filter."""

from fractions import Fraction
from itertools import permutations
from random import Random


def has_bipartite_matching(rows, columns):
    if len(rows) != len(columns):
        return False
    owner = {}
    def augment(row, seen):
        for column in rows[row]:
            if column not in columns or column in seen:
                continue
            seen.add(column)
            if column not in owner or augment(owner[column], seen):
                owner[column] = row
                return True
        return False
    return all(augment(row, set()) for row in rows)


def check_grid(d, r, selected):
    # Each output is a row, each input a column. Selected ports are externally covered.
    columns = {(t, j) for t in range(d + 1) for j in range(d) if t or not (selected >> j & 1)}
    rows = {}
    for t in range(d + 1):
        for j in range(d):
            if t == d and j < r:
                continue
            rows[t, j] = [(t, j)]
            if t != d:
                rows[t, j].append((t + 1, j))
                if j:
                    rows[t, j].append((t + 1, j - 1))
    return has_bipartite_matching(rows, columns)


def interpolate_coefficient(values, target):
    # Newton series at consecutive integers. Keep only terms needed at the target power.
    diffs = list(values)
    newton = [Fraction(1)]
    answer = Fraction(0)
    for i in range(len(values)):
        if target < len(newton):
            answer += diffs[0] * newton[target]
        diffs = [b - a for a, b in zip(diffs, diffs[1:])]
        newton = [((newton[j-1] if j else 0) - i * (newton[j] if j < len(newton) else 0)) / (i + 1)
                  for j in range(min(len(newton), target) + 1)]
    return answer


def det(matrix):
    # Fraction-free elimination, with row swaps at a zero pivot.
    m = [row[:] for row in matrix]
    sign = previous = 1
    for i in range(len(m) - 1):
        j = next((k for k in range(i, len(m)) if m[k][i]), None)
        if j is None:
            return 0
        if j != i:
            m[i], m[j] = m[j], m[i]
            sign *= -1
        pivot = m[i][i]
        for row in m[i + 1:]:
            for col in range(i + 1, len(m)):
                row[col] = (row[col] * pivot - row[i] * m[i][col]) // previous
        previous = pivot
    return sign * m[-1][-1]


def check_ladder(n, rng):
    # Order the bipartition by column. The all-vertical reference is the identity permutation.
    k = rng.randint(1, 3)
    pairs = list(range(n))
    rng.shuffle(pairs)
    order = [v for i in pairs for v in (2*i, 2*i+1)]
    blossoms = [set(order[:m]) for m in range(3, 2*n, 2) if rng.randrange(4)]
    dual = [(1 << (35+4*j)) + rng.randint(1, 10) for j in range(len(blossoms))]
    potentials = [rng.randrange(-5, 6) for _ in order]
    data = {}
    for i in range(n):
        j_list = [j for j in (i - 1, i, i + 1) if 0 <= j < n]
        for j in j_list:
            u, v = 2*i+(i%2), 2*j+1-(j%2)
            horizontal_bottom = i != j and u % 2 == 1
            crossed = [p for p, shore in enumerate(blossoms) if (u in shore) != (v in shore)]
            slack = 0 if i == j or rng.randrange(4) else rng.randint(1, 3)
            cost = potentials[u] + potentials[v] + slack + sum(dual[p] for p in crossed)
            data[i, j] = (cost, slack, len(crossed), rng.randrange(1 << k),
                          -1 if horizontal_bottom else 1)
    direct = []
    for perm in permutations(range(n)):
        if any((i, j) not in data for i, j in enumerate(perm)):
            continue
        cost = label = 0
        for i, j in enumerate(perm):
            raw, _, _, a, _ = data[i, j]
            cost += raw
            label ^= a
        direct.append((cost, label))
    best = min(c for c, _ in direct)
    expected = [sum(c == best and a == u for c, a in direct) for u in range(1 << k)]
    degree = n * len(blossoms)
    coefficients = []
    for u in range(1 << k):
        evaluations = []
        for z in range(degree + 1):
            matrix = [[0]*n for _ in range(n)]
            for (i, j), (_, slack, power, label, direction) in data.items():
                if not slack:
                    char = -1 if (u & label).bit_count() % 2 else 1
                    matrix[i][j] = direction * char * z**power
            evaluations.append(det(matrix))
        coefficients.append(interpolate_coefficient(evaluations, len(blossoms)))
    counts = [sum(((-1)**((u & a).bit_count())) * val for u, val in enumerate(coefficients)) / (1 << k)
              for a in range(1 << k)]
    assert counts == expected
    return len(direct), len(counts)


def main():
    ports = 0
    for d in range(1, 8):
        for r in range(d+1):
            for selected in range(1 << d):
                assert check_grid(d, r, selected) == (selected.bit_count() == r)
                ports += 1
    rng = Random(199927)
    values = [check_ladder(rng.randint(2, 6), rng) for _ in range(60)]
    print(ports, "planar-port states,", sum(x for x, _ in values), "direct matching costs,",
          sum(x for _, x in values), "recovered optimal signature counts on 60 ladders")


if __name__ == '__main__':
    main()
