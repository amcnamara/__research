"""Check the signed independent-set score and local marginals of diagonal circuits."""

from cmath import exp
from itertools import combinations, product
from math import cos, prod, sin
from random import Random

from thermal_parity_at_exact_interaction_order import labels


def conflict_score(rows):
    vertices = labels(rows)
    edges = [(i, j) for i, (ci, si, xi) in enumerate(vertices)
             for j, (cj, sj, xj) in enumerate(vertices[:i])
             if ci == cj or (xi ^ xj) & si & sj]
    n = len(vertices)
    assert n == 6 * len(rows)
    assert sum(vertices[i][0] == vertices[j][0] for i, j in edges) == 15 * len(rows)
    degrees = [0] * n
    for i, j in edges:
        degrees[i] += 1
        degrees[j] += 1

    max_sum = None
    for signs in product((-1, 1), repeat=n):
        quadratic = sum(signs[i] * signs[j] for i, j in edges)
        linear = sum((d-2) * z for d, z in zip(degrees, signs))
        scores = []
        for anchor in (-1, 1):
            selected = [s != anchor for s in signs]
            score = sum(selected) - sum(selected[i] and selected[j] for i, j in edges)
            assert 4 * score == 12 * len(rows) - len(edges) + anchor*linear - quadratic
            scores.append(score)
        assert sum(scores) <= 0
        max_sum = sum(scores) if max_sum is None else max(max_sum, sum(scores))
    return 2**n, max_sum, degrees


def random_basis(rng):
    # SU(2) followed by an independent global phase.
    a = rng.uniform(0.1, 1.4)
    u = exp(1j * rng.uniform(-3, 3)) * cos(a)
    v = exp(1j * rng.uniform(-3, 3)) * sin(a)
    global_phase = exp(1j * rng.uniform(-3, 3))
    return [[global_phase * z for z in row] for row in [(u, -v.conjugate()), (v, u.conjugate())]]


def direct_probabilities(inputs, basis, unary, gates):
    n = len(inputs)
    state = []
    for w in range(1 << n):
        z = [(w >> i) & 1 for i in range(n)]
        phase = sum(unary[i][z[i]] for i in range(n))
        phase += sum(angle[z[i]][z[j]] for (i, j), angle in gates.items())
        state.append(prod(inputs[i][z[i]] for i in range(n)) * exp(1j * phase))
    for i, matrix in enumerate(basis):
        for w in range(1 << n):
            if not w >> i & 1:
                other = w ^ (1 << i)
                a, b = state[w], state[other]
                state[w] = matrix[0][0] * a + matrix[0][1] * b
                state[other] = matrix[1][0] * a + matrix[1][1] * b
    probs = [abs(a)**2 for a in state]
    assert abs(sum(probs) - 1) < 1e-12
    return probs


def conditional_moment(sites, inputs, basis, unary, gates):
    # Trace out the exterior before the final product rotation. Each exterior
    # input bit has its own independent two-term phase average for fixed x,y.
    n = len(inputs)
    outside = [j for j in range(n) if j not in sites]
    result = 0j
    for left, right in product(product((0, 1), repeat=len(sites)), repeat=2):
        x, y = dict(zip(sites, left)), dict(zip(sites, right))
        rho = prod(inputs[i][x[i]] * inputs[i][y[i]].conjugate() for i in sites)
        phase = sum(unary[i][x[i]] - unary[i][y[i]] for i in sites)
        for i, j in combinations(sites, 2):
            phase += gates[i,j][x[i]][x[j]] - gates[i,j][y[i]][y[j]]
        rho *= exp(1j * phase)
        for j in outside:
            factor = 0j
            for z in (0, 1):
                shift = 0.
                for i in sites:
                    if i < j:
                        shift += gates[i,j][x[i]][z] - gates[i,j][y[i]][z]
                    else:
                        shift += gates[j,i][z][x[i]] - gates[j,i][z][y[i]]
                factor += abs(inputs[j][z])**2 * exp(1j * shift)
            rho *= factor
        observable = prod(sum((-1)**z * basis[i][z][x[i]] * basis[i][z][y[i]].conjugate()
                              for z in (0, 1)) for i in sites)
        result += rho * observable
    return result


def check_diagonal_circuits():
    rng = Random(46321)
    count, max_error = 0, 0.
    for n in (2, 4, 6, 7):
        for trial in range(3):
            inputs = [tuple(row[0] for row in random_basis(rng)) for _ in range(n)]
            if trial == 1:
                inputs[-1] = (0j, exp(1j*0.37))
            basis = [random_basis(rng) for _ in range(n)]
            unary = [[rng.uniform(-3, 3) for _ in range(2)] for _ in range(n)]
            gates = {(i,j): [[rng.uniform(-3, 3) for _ in range(2)] for _ in range(2)]
                     for i,j in combinations(range(n), 2)}
            probs = direct_probabilities(inputs, basis, unary, gates)
            for order in (1, 2):
                for sites in combinations(range(n), order):
                    mask = sum(1 << i for i in sites)
                    expected = sum(p * (-1)**((w & mask).bit_count()) for w, p in enumerate(probs))
                    obtained = conditional_moment(sites, inputs, basis, unary, gates)
                    error = abs(obtained - expected)
                    max_error = max(max_error, error)
                    assert error < 2e-12
                    count += 1
    print(f"{count} one- and two-output moments from 12 dense phase circuits; max error {max_error:.2g}")


if __name__ == "__main__":
    one, sharp, _ = conflict_score([(1, 2, -3)])
    two, _, degrees = conflict_score([(1, 2, 3), (-2, 3, 4)])
    assert sharp == 0 and len(set(degrees)) > 1
    print(f"{one+two} conflict-graph configurations checked at both anchors")
    check_diagonal_circuits()
