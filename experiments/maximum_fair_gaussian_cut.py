"""Exact weighted cut controls for fair Gaussian occupations and the SAT path graph."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

from mean_cut_of_uniform_perfect_words import logical_graph
from occupation_biases_of_gaussian_nae_words import dense_gates, gaussian_state, majorana, occupations, phase


def matching(n, weights):
    graph = [[] for _ in range(n)]
    for (u, v), weight in weights.items():
        graph[u].append((v, weight))
        graph[v].append((u, weight))

    @cache
    def best(mask):
        if not mask:
            return 0, ()
        first = mask & -mask
        u = first.bit_length() - 1
        rest = mask ^ first
        target = best(rest)
        for v, weight in graph[u]:
            if rest >> v & 1:
                score, edges = best(rest ^ (1 << v))
                if weight + score > target[0]:
                    target = weight + score, ((u, v),) + edges
        return target

    return best((1 << n) - 1)


def matching_law(n, pairs):
    # Matching pairs have a single occupied mode. Unmatched modes are fair.
    return {x: 1 for x in range(1 << n) if all((x >> u ^ x >> v) & 1 for u, v in pairs)}


def expected_cut(law, weights):
    return F(sum(mass * weight for x, mass in law.items() for (i, j), weight in weights.items()
                 if (x >> i ^ x >> j) & 1), sum(law.values()))


def slater():
    # Occupy three orthogonal orbitals [I;U]/sqrt(2), U a rational reflection.
    # Use unnormalized Gaussian integers, with additional orbital phases below.
    v = (1, 2, 2)
    state = {0: (1, 0)}
    for j in range(3):
        column = [9 * (i == j) for i in range(3)] + [9 * (i == j) - 2 * v[i] * v[j] for i in range(3)]
        nxt = {}
        for x, (a, b) in state.items():
            for i, coefficient in enumerate(column):
                if not coefficient or x >> i & 1:
                    continue
                sign = (-1) ** ((x & ((1 << i) - 1)).bit_count() % 2)
                y = x | (1 << i)
                old_a, old_b = nxt.get(y, (0, 0))
                nxt[y] = old_a + sign * coefficient * a, old_b + sign * coefficient * b
        state = nxt
    return {x: phase(value, (x & 21).bit_count()) for x, value in state.items() if any(value)}


def particle_hole(state, indices):
    for i in indices:
        nxt = {}
        for x, value in state.items():
            y, p = majorana(x, 2 * i)
            nxt[y] = phase(value, p)
        state = nxt
    return state


def quadratic_mean(state, norm, left, right, create_left):
    # Direct Fock basis expectation of c†_left c_right or c_left c_right.
    real = imag = 0
    for x, (a, b) in state.items():
        if not x >> right & 1:
            continue
        first = x ^ (1 << right)
        if bool(first >> left & 1) == create_left:
            continue
        final = first ^ (1 << left)
        u, v = state.get(final, (0, 0))
        sign = (-1) ** (((x & ((1 << right) - 1)).bit_count() + (first & ((1 << left) - 1)).bit_count()) % 2)
        real += sign * (a * u + b * v)
        imag += sign * (b * u - a * v)
    return F(real, norm), F(imag, norm)


def balanced_control(state, kept):
    n = len(kept)
    law = {}
    for x, (a, b) in state.items():
        word = sum(((x >> site) & 1) << i for i, site in enumerate(kept))
        law[word] = law.get(word, 0) + a * a + b * b
    norm = sum(law.values())
    for i, site in enumerate(kept):
        assert sum(w for word, w in law.items() if word >> i & 1) * 2 == norm
        assert quadratic_mean(state, norm, site, site, True) == (F(1, 2), 0)
    fractions = {}
    pairing = False
    for i, j in combinations(range(n), 2):
        normal = quadratic_mean(state, norm, kept[i], kept[j], True)
        anomalous = quadratic_mean(state, norm, kept[i], kept[j], False)
        edge_weight = 4 * sum(z * z for z in normal)
        anomalous_weight = 4 * sum(z * z for z in anomalous)
        cov = F(sum((-1) ** ((word >> i ^ word >> j) & 1) * w for word, w in law.items()), norm)
        assert cov == anomalous_weight - edge_weight
        pairing |= bool(anomalous_weight)
        fractions[i, j] = edge_weight
    for i in range(n):
        assert sum(w for pair, w in fractions.items() if i in pair) <= 1
    for size in range(1, n + 1, 2):
        for odd in combinations(range(n), size):
            assert sum(fractions[e] for e in combinations(odd, 2)) <= size // 2
    return law, fractions, pairing


def weighted_graphs():
    rng = Random(601)
    base = slater()
    tests = [(base, tuple(range(6))), (particle_hole(base, (0, 4)), tuple(range(6))),
             (particle_hole(base, (1, 2)), (0, 1, 3, 4, 5))]
    cases = 0
    for index, (state, kept) in enumerate(tests):
        n = len(kept)
        law, fractions, pairing = balanced_control(state, kept)
        assert pairing == (index != 0)
        for _ in range(45):
            weights = {e: rng.randrange(8) for e in combinations(range(n), 2)}
            weight, pairs = matching(n, weights)
            upper = F(sum(weights.values()) + weight, 2)
            assert expected_cut(law, weights) <= (sum(weights.values()) + sum(weights[e] * fractions[e] for e in weights)) / 2 <= upper
            chart = matching_law(n, pairs)
            assert expected_cut(chart, weights) == upper
            cases += 1
    for n in (3, 5, 7, 9):
        cycle = {tuple(sorted((i, (i + 1) % n))): 1 for i in range(n)}
        relaxed = {e: F(1, 2) for e in cycle}
        assert all(sum(w for e, w in relaxed.items() if i in e) == 1 for i in range(n))
        real, pairs = matching(n, cycle)
        assert real == n // 2 < sum(relaxed.values()) == F(n, 2)
        assert expected_cut(matching_law(n, pairs), cycle) == F(n + real, 2)
    return cases


def compiled_controls():
    fixtures = [(3, [(1, -2, 3)]), (4, [(1, 2, 3), (-2, 3, 4)]),
                (3, [(1, 2, 3), (1, -2, 3), (1, 2, -3), (1, -2, -3)])]
    certificates = direct = 0
    for n, clauses in fixtures:
        logical = logical_graph(n, clauses)
        for r in (1, 2, 5):
            vertices = 2 * n
            physical = {}
            certificate = []
            used = set()
            for u, v in logical:
                for _ in range(r):
                    a, b = vertices, vertices + 1
                    vertices += 2
                    for e in ((u, a), (a, b), (b, v)):
                        edge = tuple(sorted(e))
                        assert edge not in physical
                        physical[edge] = 1
                    if u // 2 == v // 2 and u not in used:
                        certificate.extend(((u, a), (b, v)))
                        used.update((u, v))
                    else:
                        certificate.append((a, b))
            size = 9 * len(clauses) * r + n
            assert all(tuple(sorted(e)) in physical for e in certificate)
            assert sorted(i for e in certificate for i in e) == list(range(vertices))
            assert len(certificate) == size == vertices // 2
            assert F(len(physical) + size, 2 * len(physical)) == F(2, 3) + F(n, 54 * len(clauses) * r)
            # An independent generic matching computation on the smallest graph.
            if len(clauses) == 1 and r == 1:
                assert matching(vertices, physical)[0] == size
                direct += 1
            certificates += 1
    return certificates, direct


def check_two_bit_table(counts):
    # Table order (00,01,10,11). The square of the off-diagonal suffices
    # for both principal minors of the two-site occupation kernel.
    norm = sum(counts)
    target = [F(x, norm) for x in counts]
    p = target[2] + target[3]
    q = target[1] + target[3]
    covariance = target[3] - p * q
    flipped = covariance > 0
    if flipped:
        q = 1 - q
        covariance = -covariance
    offdiag_squared = -covariance
    assert 0 <= offdiag_squared <= min(p * q, (1 - p) * (1 - q))
    both = p * q - offdiag_squared
    neither = (1 - p) * (1 - q) - offdiag_squared
    recovered = [neither, q - both, p - both, both]
    if flipped:
        recovered = [recovered[i ^ 1] for i in range(4)]
    assert target == recovered
    return target


def path_components():
    checked = 0
    for counts in product(range(4), repeat=4):
        if any(counts):
            check_two_bit_table(counts)
            checked += 1
    a, b = F(-30, 91), F(9, 91)
    for left, right in product((0, 1), repeat=2):
        counts = [2 ** ((left != x) + (x != y) + (y != right)) for x, y in product((0, 1), repeat=2)]
        table = check_two_bit_table(counts)
        assert sum(counts) == (13 if left == right else 14)
        left_spin, right_spin = 1 - 2 * left, 1 - 2 * right
        first_mean = sum(w * (1 - 2 * (i // 2)) for i, w in enumerate(table))
        last_mean = sum(w * (1 - 2 * (i % 2)) for i, w in enumerate(table))
        assert first_mean == a * left_spin + b * right_spin
        assert last_mean == a * right_spin + b * left_spin
    return checked


def residual_controls():
    a, b = F(-30, 91), F(9, 91)
    repeat = 5
    oriented = [(0, 2 + 2 * j, 1) for j in range(repeat)] + [(1, 3 + 2 * j, 0) for j in range(repeat)]
    # On each rail assignment exactly center the *sum* with arbitrary h;
    # with two independent paths its exact conditional variance doubles.
    centered = 0
    for x, y in product((-1, 1), repeat=2):
        table = []
        for u, v in product((-1, 1), repeat=2):
            table.append((u, v, 2 ** ((x != u) + (u != v) + (v != y))))
        norm = sum(w for _, _, w in table)
        for hx, hy in product((F(-1), F(-1, 3), F(2, 5), F(1)), repeat=2):
            values = [((x - hx) * (u - a * x - b * y) + (y - hy) * (v - a * y - b * x), F(w, norm))
                      for u, v, w in table]
            assert sum(z * p for z, p in values) == 0
            variance = sum(z ** 2 * p for z, p in values)
            assert sum((s + t) ** 2 * p * q for s, p in values for t, q in values) == 2 * variance
            centered += 1

    states = [particle_hole(slater(), (1, 4)), dict(enumerate(gaussian_state(6, dense_gates(6))))]
    values = []
    for j, state in enumerate(states):
        amplitudes = [state.get(x, (0, 0)) for x in range(64)]
        law = occupations(amplitudes, [0, 3, 1, 4, 2, 5])
        # Fermionic products of the explicit Gaussian factors. The fair case
        # uses paired Bell states; the other two-site table is particle–hole DPP.
        table = (1, 0, 0, 1) if j == 0 else (3, 1, 2, 9)
        check_two_bit_table(table)
        for start in (6, 8, 10):
            law = {x | (k << start): w * q for x, w in law.items() for k, q in enumerate(table) if q}
        total = sum(law.values())
        spins = {x: tuple(1 - 2 * (x >> i & 1) for i in range(12)) for x in law}
        means = [F(sum(w * spins[x][i] for x, w in law.items()), total) for i in range(12)]
        assert (not any(means)) == (j == 0)
        if j:
            assert any(means[:2])
        variances = [1 - h * h for h in means[:2]]

        def cov(i, k):
            return F(sum(w * spins[x][i] * spins[x][k] for x, w in law.items()), total) - means[i] * means[k]

        direct = sum(w * (spins[x][i] - means[i]) * (spins[x][v] - a * spins[x][i] - b * spins[x][k])
                     for x, w in law.items() for i, v, k in oriented) / total
        calculated = sum(cov(i, v) - a * variances[i] - b * cov(i, k) for i, v, k in oriented)
        lower = (F(3 * repeat, 13) - 1) * sum(variances)
        assert calculated == direct >= lower > 0
        assert all(sum(abs(cov(i, v)) for row, v, _ in oriented if i == row) <= variances[i] for i in (0, 1))
        values.append(float(direct))
    return centered, values


def rail_floors():
    edges = logical_graph(3, [(1, -2, 3)])
    width, repeat = 6, 5
    degree = max(sum(i in e for e in edges) for i in range(width))
    floor = F(13 ** (repeat * degree), 13 ** (repeat * degree) + 14 ** (repeat * degree))
    masses = {}
    for x in range(1 << width):
        cut = sum((x >> i ^ x >> j) & 1 for i, j in edges)
        masses[x] = 14 ** (repeat * cut) * 13 ** (repeat * (len(edges) - cut))
    for length in range(width):
        for prefix in range(1 << length):
            parts = [sum(w for x, w in masses.items() if x % (1 << (length + 1)) == prefix + (bit << length))
                     for bit in (0, 1)]
            assert F(min(parts), sum(parts)) >= floor
    binomial = [comb(width, k) * floor ** k * (1 - floor) ** (width - k) for k in range(width + 1)]
    for center in masses:
        for k in range(width + 1):
            ball = F(sum(w for x, w in masses.items() if (x ^ center).bit_count() <= k), sum(masses.values()))
            assert ball <= sum(binomial[:k + 1])
    return len(masses) * (width + 1)


if __name__ == '__main__':
    centered, values = residual_controls()
    print(f'{centered} exact centered two-path controls; summed Gaussian residuals {values[0]:.6f}, {values[1]:.6f}')
    print(f'{rail_floors()} rail Hamming balls bounded by the finite-energy binomial law')
    print(f'{path_components()} exact two-mode tables, four conditional Gaussian path laws and both oriented residuals')
    print(f'{weighted_graphs()} exact weighted Gaussian cut bounds and matching attainments; four odd-cycle fractional gaps')
    certificates, direct = compiled_controls()
    print(f'{certificates} compiled perfect-matching certificates and {direct} direct physical matching optimum')
