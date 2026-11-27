"""Check constrained planar Ising moments and the parsimonious crossing with exact arithmetic."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod

PRIME = 65537
EIGHTH_ROOT = pow(3, (PRIME - 1) // 8, PRIME)


def residue(value):
    value = Fraction(value)
    return value.numerator * pow(value.denominator, -1, PRIME) % PRIME


def determinant(matrix):
    matrix = [row[:] for row in matrix]
    det = 1
    for i in range(len(matrix)):
        j = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if j is None:
            return 0
        if j != i:
            matrix[i], matrix[j] = matrix[j], matrix[i]
            det = -det
        det = det * matrix[i][i] % PRIME
        inverse = pow(matrix[i][i], -1, PRIME)
        for row in matrix[i + 1:]:
            if row[i]:
                scale = row[i] * inverse % PRIME
                for j in range(i, len(row)):
                    row[j] = (row[j] - scale * matrix[i][j]) % PRIME
    return det


def interpolate(values):
    """Coefficients in the monomial basis from the values at consecutive integers."""
    power_basis = [1]
    result = [0] * len(values)
    for degree in range(len(values)):
        for i, value in enumerate(power_basis):
            result[i] = (result[i] + values[0] * value) % PRIME
        values = [(b-a) % PRIME for a, b in zip(values, values[1:])]
        next_basis = [0] * (len(power_basis) + 1)
        for i, value in enumerate(power_basis):
            next_basis[i] -= degree * value
            next_basis[i+1] += value
        power_basis = [x * pow(degree+1, -1, PRIME) % PRIME for x in next_basis]
    return result


def even_sum(edges, weights):
    # Edges of a rectilinear drawing, with eighth-root phases for quarter turns.
    directions = {1: 0, 3: 1, -1: 2, -3: 3}
    arcs = [(s, t, directions[t-s], i) for i, (u, v) in enumerate(edges) for s, t in [(u, v), (v, u)]]
    terms = []
    for i, (u, v, incoming, _) in enumerate(arcs):
        for j, (a, b, outgoing, edge) in enumerate(arcs):
            if a == v and b != u:
                turn = (outgoing-incoming+2) % 4 - 2
                phase = pow(EIGHTH_ROOT, turn, PRIME)
                terms.append((i, j, phase * weights[edge] % PRIME))
    values = []
    for t in range(len(arcs) + 1):
        matrix = [[int(i == j) for j in range(len(arcs))] for i in range(len(arcs))]
        for i, j, weight in terms:
            matrix[i][j] = -t*weight % PRIME
        values.append(determinant(matrix))
    square = interpolate(values)
    root = [1]
    for k in range(1, len(edges)+1):
        root.append((square[k]-sum(root[i]*root[k-i] for i in range(1, k))) * pow(2, -1, PRIME) % PRIME)
    assert [sum(root[i]*root[k-i] for i in range(max(0,k-len(edges)), min(k,len(edges))+1)) % PRIME
            for k in range(2*len(edges)+1)] == square
    return sum(root) % PRIME


def plane_control():
    edges = [(u, u+h) for u in range(9) for h in (1, 3) if (h == 1 and u%3 < 2) or (h == 3 and u < 6)]
    weights = [Fraction((-1)**i*(i%3+1), 5) for i in range(len(edges))]
    residues = list(map(residue, weights))
    reference = (0, 4, 8)
    direct = defaultdict(Fraction)
    for spin in product((-1, 1), repeat=9):
        if all(spin[j] == spin[0] for j in reference):
            mass = prod(1+w*spin[u]*spin[v] for (u,v), w in zip(edges, weights))
            direct[None] += mass
            for i in range(9):
                direct[i] += mass * spin[0] * spin[i]
    tree = [(0,1), (1,2), (0,3), (1,4), (2,5), (3,6), (4,7), (5,8)]
    cache = {}

    def moment(target):
        if target not in cache:
            boundary = target
            weights_copy = residues[:]
            factor = 1
            for parent, child in reversed(tree):
                if (boundary >> child) & 1:
                    boundary ^= (1 << parent) ^ (1 << child)
                    edge = edges.index((parent, child))
                    factor = factor * weights_copy[edge] % PRIME
                    weights_copy[edge] = pow(weights_copy[edge], -1, PRIME)
            assert boundary == 0
            cache[target] = factor * even_sum(edges, weights_copy) % PRIME
        return cache[target]

    masks = [0, (1 << 0) ^ (1 << 4), (1 << 0) ^ (1 << 8), (1 << 4) ^ (1 << 8)]
    norm = sum(moment(m) for m in masks) % PRIME
    assert norm == residue(direct[None] * 4 / 2**9)
    for i in range(9):
        value = sum(moment(m ^ 1 ^ (1 << i)) for m in masks) * pow(norm, -1, PRIME) % PRIME
        assert value == residue(direct[i]/direct[None])
    tiny = Fraction(1, 1000)
    positive = Fraction(1)-tiny
    ghosts = {}
    for spin in product((-1, 1), repeat=9):
        g = tuple(spin[i] for i in reference)
        ghosts[g] = ghosts.get(g, 0) + prod(1+positive*spin[u]*spin[v] for u,v in edges)
    partition = sum(ghosts.values())
    pair_error = sorted(sum(w for g,w in ghosts.items() if g[i] != g[j])/partition
                        for i,j in [(0,1),(0,2),(1,2)])
    fail = sum(w for g,w in ghosts.items() if len(set(g)) != 1)/partition
    assert fail <= sum(pair_error[:2]) < Fraction(1,10)
    return len(cache), (1+direct[2]/direct[None])/2


def crossing_control():
    zero_counts = {}
    for a, b, out_a, out_b in product(range(2), repeat=4):
        count = 0
        for d, u, v, w in product(range(2), repeat=4):
            energy = (a+b-d-2*u)**2 + (a+d-out_b-2*v)**2 + (b+d-out_a-2*w)**2
            count += int(energy == 0)
        zero_counts[a, b, out_a, out_b] = count
        assert count == int(a == out_a and b == out_b)
    return sum(zero_counts.values()), len(zero_counts)


if __name__ == "__main__":
    print("distinct planar determinant moments and a pinned spin agreement", plane_control())
    print("crossing zero lifts across all terminal assignments", crossing_control())
