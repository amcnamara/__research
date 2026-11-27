"""Simulate the coherent row substitution and native-word Fourier readout."""

from cmath import exp
from collections import Counter, defaultdict
from math import cos, pi, sin, sqrt
from random import Random


TOL = 2e-10


def close(a, b):
    assert abs(a - b) < TOL, (a, b)


def phase(s, x):
    return -1 if (s & x).bit_count() % 2 else 1


def inner(a, b):
    return sum(x.conjugate() * y for x, y in zip(a, b))


def fourier(values):
    """Normalized Hadamard transform on the complete packed mask register."""
    stride = 1
    while stride < len(values):
        for start in range(0, len(values), 2 * stride):
            for i in range(start, start + stride):
                a, b = values[i], values[i + stride]
                values[i], values[i + stride] = a + b, a - b
        stride *= 2
    scale = sqrt(len(values))
    return [x / scale for x in values]


def projector_circuit(vector):
    # A unitary that writes the address projector's result into a work bit.
    d = len(vector)
    matrix = []
    for row in range(2 * d):
        line = []
        for col in range(2 * d):
            p = vector[row % d] * vector[col % d].conjugate()
            line.append((int(row == col) - p) if row // d == col // d else p)
        matrix.append(line)
    return matrix


def complex_circuit(d, packed):
    rng = Random(10173 + packed)
    size = 2 * d
    u = [[complex(i == j) for j in range(size)] for i in range(size)]
    # Complex Givens rotations on the full work/address/side system.
    for _ in range(6):
        order = list(range(size))
        rng.shuffle(order)
        for i, j in zip(order[::2], order[1::2]):
            angle = rng.uniform(0.15, 1.45)
            c = cos(angle)
            s = sin(angle) * exp(1j * rng.uniform(0, 2 * pi))
            a, b = u[i], u[j]
            u[i] = [c * x - s.conjugate() * y for x, y in zip(a, b)]
            u[j] = [s * x + c * y for x, y in zip(a, b)]
    return u


def simulate(n, k, sides, make_circuit):
    """The side vectors include square-root mixture weights (a purification)."""
    side_dim = len(sides[0])
    close(sum(inner(v, v) for v in sides), 1)
    d = k * side_dim
    D = 1 << n
    public_size = D**k
    public_scale = sqrt(k * public_size)
    centered = [0.0] * D
    uncentered = [0.0] * D
    amplitudes = defaultdict(lambda: [0j] * public_size)
    matrix_formula = defaultdict(lambda: [0j] * D)
    duplicates = 0
    nonprojective = 0.0
    two_dimensional = 0.0
    complex_entries = 0.0
    side_transitions = 0.0
    for packed in range(public_size):
        rows = [(packed >> (n * j)) & (D - 1) for j in range(k)]
        duplicates += int(len(set(rows)) < k)
        u = make_circuit(rows, packed)
        # Form the effect independently by retaining the work-one output rows.
        accept_columns = [[row[col] for row in u[d:]] for col in range(d)]
        effect = [[inner(v, w) for w in accept_columns] for v in accept_columns]
        nonprojective += sum(effect[i][i].real for i in range(d)) - sum(
            abs(entry)**2 for row in effect for entry in row)
        two_dimensional = max(two_dimensional,
                              (effect[0][0] * effect[1][1]).real - abs(effect[0][1])**2)
        complex_entries += sum(abs(entry.imag) for row in effect for entry in row)
        side_transitions += sum(abs(effect[i][j]) for i in range(d) for j in range(d)
                                if i % side_dim != j % side_dim)

        # Direct probabilities of accepting c_R(x) at this particular mask.
        probs = []
        for x in range(D):
            signs = [phase(r, x) / sqrt(k) for r in rows]
            prob = 0.0
            for side in sides:
                state = [v * s for v in signs for s in side]
                prob += sum(abs(sum(a * b for a, b in zip(row[:d], state)))**2
                            for row in u[d:])
            probs.append(prob)
        conditional = sum(probs) / D
        trace_duplicate = 0j
        trace_identity = 0j
        for i in range(k):
            for j in range(k):
                element = sum(v.conjugate() * effect[i * side_dim + a][j * side_dim + b] * w
                              for side in sides for a, v in enumerate(side)
                              for b, w in enumerate(side)) / k
                if rows[i] == rows[j]:
                    trace_duplicate += element
                if i == j:
                    trace_identity += element
        close(conditional, trace_duplicate)
        for x in range(D):
            centered[x] += (probs[x] - conditional) / public_size
            uncentered[x] += (probs[x] - trace_identity.real) / public_size

        for j in range(k):
            for member, side in enumerate(sides):
                # Apply U, flip phase on the accepting work bit, apply U†.
                after = [sum(row[j * side_dim + h] * val for h, val in enumerate(side))
                         for row in u]
                reflected = [z if r < d else -z for r, z in enumerate(after)]
                clean = [sum(u[r][c].conjugate() * val for r, val in enumerate(reflected))
                         for c in range(d)]
                for i in range(k):
                    s = rows[i] ^ rows[j]
                    if i == j or s == 0:
                        continue
                    # Reversibly replace row i by row i XOR row j on this branch.
                    moved = packed ^ (rows[j] << (n * i))
                    assert (moved >> (n * i)) & (D - 1) == s
                    for h in range(side_dim):
                        key = i, j, member, h
                        amplitudes[key][moved] += clean[i * side_dim + h] / public_scale
                        entry = sum(effect[i * side_dim + h][j * side_dim + b] * w
                                    for b, w in enumerate(side))
                        for x in range(D):
                            matrix_formula[key][x] -= (2 * phase(s, x) * entry
                                                       / (sqrt(k) * public_size))

    probability = [0.0] * D
    for key, values in amplitudes.items():
        i = key[0]
        transformed = fourier(values)
        for x in range(D):
            # All other public rows have Fourier outcome zero.
            amplitude = transformed[x << (n * i)]
            close(amplitude, matrix_formula[key][x])
            probability[x] += abs(amplitude)**2
    assert duplicates > 0
    close(sum(centered), 0)
    for p, a in zip(probability, centered):
        assert p + TOL >= 4 * a**2 / (k - 1)
    assert sum(probability) <= 1 + TOL
    return probability, centered, uncentered, (nonprojective, two_dimensional,
                                               complex_entries, side_transitions)


def sharp_projectors():
    for n, k in [(1, 2), (2, 3), (2, 4), (3, 2)]:
        D = 1 << n
        target = D - 1
        def circuit(rows, _):
            return projector_circuit([phase(r, target) / sqrt(k) for r in rows])
        prob, centered, wrong, _ = simulate(n, k, [[1]], circuit)
        expected = (1 - 1 / k) * (1 - 1 / D)
        close(centered[target], expected)
        close(prob[target], 4 * expected**2 / (k - 1))
        close(wrong[target] - centered[target], (1 - 1 / k) / D)


def mixed_complex_test():
    # A strictly mixed qubit with complex coherence in the computational basis.
    sides = [[sqrt(0.37), 0], [sqrt(0.63 / 2), 1j * sqrt(0.63 / 2)]]
    prob, centered, _, metrics = simulate(2, 3, sides, lambda _, r: complex_circuit(6, r))
    assert all(v > 0.01 for v in metrics)
    assert max(map(abs, centered)) > 0.001
    assert max(p - 2 * a**2 for p, a in zip(prob, centered)) > 0.001
    # Change the decomposition of the same side density matrix by a complex
    # unitary on the untouched reference. The observable probabilities agree.
    rotated = [[(a + 1j * b) / sqrt(2) for a, b in zip(*sides)],
               [(1j * a + b) / sqrt(2) for a, b in zip(*sides)]]
    p2, a2, _, _ = simulate(2, 3, rotated, lambda _, r: complex_circuit(6, r))
    for a, b in zip(prob + centered, p2 + a2):
        close(a, b)


def diffuse_bent_test():
    n, k = 4, 2
    D = 1 << n
    def bent(s):
        return (-1)**(((s & (s >> 1)) & 0b0101).bit_count() % 2)
    def circuit(rows, _):
        return projector_circuit([1 / sqrt(2), bent(rows[0] ^ rows[1]) / sqrt(2)])
    prob, centered, _, _ = simulate(n, k, [[1]], circuit)
    fourier_signs = []
    for x in range(D):
        hat = sum(bent(s) * phase(s, x) for s in range(D)) / D
        close(abs(hat), 1 / sqrt(D))
        fourier_signs.append(round(hat * sqrt(D)))
        close(2 * centered[x], hat - 1 / D)
        close(prob[x], (hat - 1 / D)**2)
    assert Counter(fourier_signs) == {1: 10, -1: 6}
    close(sum(prob), 15 / 16)
    close(max(prob), 25 / 256)


if __name__ == "__main__":
    sharp_projectors()
    mixed_complex_test()
    diffuse_bent_test()
    print("4 sharp projectors, 2 mixed-state decompositions and 16 diffuse bent outputs passed")
