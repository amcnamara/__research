"""Exact integer state vectors for signed NAE cost gates and one-site X mixers."""

from collections import deque
from fractions import Fraction
from itertools import product


def angles(layer, index, mixer):
    # Rational points on the unit circle give nonuniform phases and mixers;
    # integer amplitudes share a known denominator throughout the simulation.
    key = 3 * layer + index + 2 * mixer
    m = 3 + key % 4
    n = 1 + (index + 2 * layer + mixer) % (m - 1)
    sign = -1 if (layer + 2 * index + mixer) % 3 == 0 else 1
    return m * m - n * n, sign * 2 * m * n, m * m + n * n


def failures(n, clauses, signs):
    events = []
    for sites, forbidden in zip(clauses, signs):
        assert len(set(sites)) == 3
        mask = sum(1 << i for i in sites)
        corner = sum(((forbidden >> j) & 1) << i for j, i in enumerate(sites))
        events.append([x & mask in (corner, mask ^ corner) for x in range(1 << n)])
    return events


def support_cone(clauses, roots, depth):
    active = {v for c in roots for v in clauses[c]}
    layers = []
    for _ in range(depth):
        mixers = frozenset(active)
        costs = {c for c, sites in enumerate(clauses) if active.intersection(sites)}
        layers.append((costs, mixers))
        active.update(v for c in costs for v in clauses[c])
    return layers[::-1], active


def radius_ball_is_forest(n, clauses, root, radius):
    graph = [set() for _ in range(n + len(clauses))]
    for j, sites in enumerate(clauses):
        for v in sites:
            graph[n + j].add(v)
            graph[v].add(n + j)
    distances = {n + root: 0}
    queue = deque(distances)
    while queue:
        v = queue.popleft()
        if distances[v] < radius:
            for w in graph[v]:
                if w not in distances:
                    distances[w] = distances[v] + 1
                    queue.append(w)
    return sum(len(graph[v].intersection(distances)) for v in distances) == 2 * (len(distances) - 1)


def circuit(n, clauses, signs, depth, roots=None):
    events = failures(n, clauses, signs)
    enables = None if roots is None else support_cone(clauses, roots, depth)[0]
    size = 1 << n
    real, imag = [1] * size, [0] * size
    denom = 1
    for layer in range(depth):
        for c, failed in enumerate(events):
            if enables is not None and c not in enables[layer][0]:
                continue
            a, b, h = angles(layer, c, False)
            denom *= h
            for x in range(size):
                u, v = real[x], imag[x]
                if failed[x]:
                    real[x], imag[x] = a * u - b * v, b * u + a * v
                else:
                    real[x], imag[x] = h * u, h * v
        for i in range(n):
            if enables is not None and i not in enables[layer][1]:
                continue
            a, b, h = angles(layer, i, True)
            denom *= h
            step = 1 << i
            for start in range(0, size, 2 * step):
                for x in range(start, start + step):
                    y = x + step
                    u, v, w, z = real[x], imag[x], real[y], imag[y]
                    real[x], imag[x] = a * u - b * z, a * v + b * w
                    real[y], imag[y] = a * w - b * v, a * z + b * u
    weights = [u * u + v * v for u, v in zip(real, imag)]
    assert sum(weights) == size * denom * denom
    return weights, events


def probability(result, roots):
    weights, events = result
    mass = sum(w for x, w in enumerate(weights) if all(events[c][x] for c in roots))
    return Fraction(mass, sum(weights))


def check_trees():
    clauses = [(0, 1, 2), (2, 3, 4)]
    tests = [(0,), (1,), (0, 1)]
    count = 0
    for depth in (1, 3):
        reference = circuit(5, clauses, [0, 0], depth)
        means = [probability(reference, group) for group in tests]
        assert means[0] != means[1]
        for signs in product(range(8), repeat=2):
            result = circuit(5, clauses, signs, depth)
            assert [probability(result, group) for group in tests] == means
            count += 1
    return count


def check_disjoint():
    clauses = [(j, j + 1, 6 + j) for j in range(5)]
    signs = [0, 3, 6, 1, 7]
    root, remote = 0, 4
    assert support_cone(clauses, [root], 1)[1].isdisjoint(support_cone(clauses, [remote], 1)[1])
    result = circuit(11, clauses, signs, 1)
    for roots in [(root,), (remote,), (root, remote), (1, 2)]:
        localized = circuit(11, clauses, signs, 1, roots)
        assert probability(localized, roots) == probability(result, roots)
    assert probability(result, [root, remote]) == probability(result, [root]) * probability(result, [remote])
    assert probability(result, [1, 2]) != probability(result, [1]) * probability(result, [2])


def check_cycle():
    m = 5
    n = 2 * m
    clauses = [(i, (i + 1) % m, m + i) for i in range(m)]
    # Flipping one shared incidence around the ring makes the cycle signs
    # inconsistent with any simultaneous variable and whole-clause switches.
    zero = [0] * m
    twisted = [1, 0, 0, 0, 0]
    for c in range(m):
        assert radius_ball_is_forest(n, clauses, c, 4)
        assert not radius_ball_is_forest(n, clauses, c, 6)
    baseline = circuit(n, clauses, zero, 1)
    comparisons = 0
    for signs in [twisted, [3, 5, 2, 1, 7], [2, 0, 0, 4, 5]]:
        result = circuit(n, clauses, signs, 1)
        for c in range(m):
            mu = probability(result, [c])
            assert mu == probability(baseline, [c])
            assert mu == probability(circuit(n, clauses, signs, 1, [c]), [c])
            comparisons += 1
    long_zero = circuit(n, clauses, zero, 2)
    long_twist = circuit(n, clauses, twisted, 2)
    differences = [probability(long_zero, [c]) - probability(long_twist, [c]) for c in range(m)]
    assert any(differences)
    return comparisons, max(float(abs(d)) for d in differences)


def rotate_i(amplitude, quarter_turns):
    u, v = amplitude
    return ((u, v), (-v, u), (-u, -v), (v, -u))[quarter_turns % 4]


def check_copy_gate():
    # Bits 0,1 are the chosen pair, bit 2 is the spectator, and bit 3 is
    # a reference untouched by the gates. All arithmetic is Gaussian integral.
    clauses = [(0, 1, 2)]
    checks = 0
    for signing, target in product(range(8), (-1, 1)):
        failed = failures(4, clauses, [signing])[0]
        sign_pair = (-1) ** ((signing & 3).bit_count())
        gamma_sign = -sign_pair * target  # gamma in units of pi/2
        # Complex branch coefficients on the jointly controlled, spectator,
        # and reference registers. Repeating them at each b prepares |+>_b
        # up to the common 1/sqrt(2) factor.
        def branch(x):
            a, c, ref = (x >> i & 1 for i in (0, 2, 3))
            return (1 + 2 * a + 3 * c * ref, -2 + a * c + 3 * ref)

        state = [branch(x) for x in range(16)]
        for _ in range(2):
            state = [rotate_i(v, gamma_sign) if failed[x] else v for x, v in enumerate(state)]
            state = [state[x ^ 4] for x in range(16)]
        for x in range(16):
            spin_product = 1 - 2 * ((x ^ (x >> 1)) & 1)
            # Include the exp(i gamma/2) scalar of the isolated ZZ gate.
            power = -target * (sign_pair + spin_product) // 2
            assert state[x] == rotate_i(branch(x), power)
        for x in range(16):
            other = rotate_i(state[x ^ 2], -1)
            got = (state[x][0] + other[0], state[x][1] + other[1])
            different_pair = ((x ^ (x >> 1)) & 1)
            desired = different_pair == (target < 0)
            # The |+> input and the -pi/4 X rotation supply 1/2 overall.
            phase = rotate_i(branch(x), (gamma_sign - 1) // 2)
            expected = (2 * phase[0], 2 * phase[1]) if desired else (0, 0)
            assert got == expected
            checks += 1
    return checks


if __name__ == '__main__':
    print(f'{check_copy_gate()} exact echo and coherent-copy amplitudes including spectator and reference')
    print(f'{check_trees()} signed tree-circuit cases with exact marginal and joint agreement')
    check_disjoint()
    print('exact disjoint-cone independence, four truncations, and dependent overlapping clauses')
    comparisons, difference = check_cycle()
    print(f'{comparisons} shallow cycle transfers; depth-two signing difference up to {difference:.6g}')
