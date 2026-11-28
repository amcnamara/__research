"""Exact Frobenius minimizers on short NAE chains and literal rounding controls."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def linear(*terms):
    result = {}
    for coefficient, vector in terms:
        for i, value in vector.items():
            result[i] = result.get(i, 0)+coefficient*value
    return {i: value for i, value in result.items() if value}


def model(k):
    # Basis consists of articulation cores, followed by three residuals per block.
    rows = [{i: F(1)} for i in range(k+1)]
    fixed = {(i, i): F(1) for i in range(k+1)}
    blocks, clauses = [], []
    for j in range(k):
        left, right = rows[j], rows[j+1]
        middle_id = len(rows)
        rows.append(linear((-1, left), (-1, right)))
        block = [j, middle_id, j+1]
        local = []
        fixed[j, j+1] = -F(1, 2)
        for edge, (a, b) in enumerate(((j, middle_id), (middle_id, j+1), (j+1, j))):
            axis = k+1+3*j+edge
            fixed[j, axis] = fixed[j+1, axis] = F(0)
            fixed[axis, axis] = F(15, 16)
            z = linear((-F(1, 4), rows[a]), (-F(1, 4), rows[b]), (1, {axis: F(1)}))
            z_id = len(rows)
            rows.append(z)
            block.append(z_id)
            local.append(((a, 1), (b, 1), (z_id, 1)))
            for i in (a, b):
                helper = linear((-F(2, 3), rows[i]), (F(2, 3), z))
                for _ in range(3):
                    helper_id = len(rows)
                    rows.append(helper)
                    block.append(helper_id)
                    local.append(((i, 1), (z_id, -1), (helper_id, 1)))
        blocks.append(block)
        clauses.append(local)
    return rows, fixed, blocks, clauses


def positive_solve(matrix):
    """Rational elimination for a positive-definite system with a final RHS."""
    n = len(matrix)
    for i in range(n):
        pivot = matrix[i][i]
        assert pivot > 0
        for j in range(i+1, n):
            factor = matrix[j][i]/pivot
            if factor:
                for col in range(i+1, n+1):
                    matrix[j][col] -= factor*matrix[i][col]
                matrix[j][i] = 0
    solution = [F(0)]*n
    for i in reversed(range(n)):
        solution[i] = (matrix[i][n]-sum(matrix[i][j]*solution[j] for j in range(i+1, n)))/matrix[i][i]
    return solution


def minimizer(k):
    rows, fixed, blocks, _ = model(k)
    n = 4*k+1
    metric = [[F(0)]*n for _ in range(n)]
    for row in rows:
        for i, a in row.items():
            for j, b in row.items():
                metric[i][j] += a*b
    free = [uv for uv in combinations_with_replacement(range(n), 2) if uv not in fixed]

    def coefficient(i, j, u, v):
        value = metric[i][u]*metric[v][j]
        return value if u == v else value+metric[i][v]*metric[u][j]

    equations = [[coefficient(i, j, u, v) for u, v in free]+
                 [-sum(value*coefficient(i, j, *uv) for uv, value in fixed.items())]
                 for i, j in free]
    solution = positive_solve(equations)
    entries = fixed | dict(zip(free, solution))
    for i, j in free:
        assert sum(value*coefficient(i, j, *uv) for uv, value in entries.items()) == 0

    def gram(i, j):
        return entries[min(i,j), max(i,j)]

    # Positive pivots certify strict feasibility of the unconstrained minimizer.
    positive_solve([[gram(i, j) for j in range(n)]+[F(0)] for i in range(n)])

    def dot(a, b):
        return sum(x*y*gram(i, j) for i, x in a.items() for j, y in b.items())

    actual = [[dot(a, b) for b in rows] for a in rows]
    assert all(actual[i][i] == 1 for i in range(len(rows)))
    for i in range(1, k):
        left = set().union(*blocks[:i])-{i}
        right = set().union(*blocks[i:])-{i}
        cross = sum(actual[a][b]**2 for a in left for b in right)
        projected = sum(actual[a][i]**2 for a in left)*sum(actual[i][b]**2 for b in right)
        assert cross <= projected
    return gram(0, k), len(free)


def literal_controls():
    # A common three-direction palette and a single perpendicular projection.
    # Nonzero test projections avoid boundary conventions for hyperplanes.
    patterns = set()
    checks = 0
    for x, y, z in product(range(-5, 6), repeat=3):
        cores = (x, y, -x-y)
        if not all(cores):
            continue
        failures = []
        for i, j in ((0, 1), (1, 2), (2, 0)):
            primary = -F(cores[i]+cores[j], 4)+z
            helpers = [-F(2, 3)*(cores[l]-primary) for l in (i, j)]
            if not primary or not all(helpers):
                break
            for core, helper in zip((cores[i], cores[j]), helpers):
                assert len({core > 0, -primary > 0, helper > 0}) > 1
            failures.append(len({cores[i] > 0, cores[j] > 0, primary > 0}) == 1)
        else:
            assert sum(failures) <= 1
            patterns.add(tuple(failures))
            # A core permutation just permutes the three edge rows.
            assert sum(failures[1:]+failures[:1]) == sum(failures)
            checks += 1
    assert len(patterns) == 4
    return checks


def banded_controls(k):
    rows, _, blocks, _ = model(k)

    def dot(a, b):
        value = F(0)
        for i, x in a.items():
            for j, y in b.items():
                if i <= k and j <= k:
                    v = F(1) if i == j else -F(1, 2) if abs(i-j) == 1 else F(0)
                else:
                    v = F(15, 16) if i == j else F(0)
                value += x*y*v
        return value

    gram = [[dot(a, b) for b in rows] for a in rows]
    assert all(gram[i][i] == 1 for i in range(len(rows)))
    assert sum(x*x for row in gram for x in row) <= 5*24**2*k
    for i, left in enumerate(blocks):
        for right in blocks[i+3:]:
            assert all(not gram[u][v] for u in left for v in right)
    return len(rows)


if __name__ == "__main__":
    expected = [-F(1, 2), F(1, 4), -F(1, 8), F(5355, 99458)]
    equations = 0
    for k, target in enumerate(expected, start=1):
        endpoint, count = minimizer(k)
        assert endpoint == target
        equations += count
        print("Blocks:", k, "minimum-Frobenius endpoint correlation:", endpoint)
    print("Verified rational stationarity equations:", equations)
    print("Literal shared-palette directions:", literal_controls())
    print("Banded comparison gram sites:", banded_controls(7))
