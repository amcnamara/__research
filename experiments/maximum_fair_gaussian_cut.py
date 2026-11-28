"""Exact weighted cut controls for fair Gaussian occupations and the SAT path graph."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from random import Random

from mean_cut_of_uniform_perfect_words import logical_graph
from occupation_biases_of_gaussian_nae_words import majorana, phase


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


if __name__ == '__main__':
    print(f'{path_components()} exact two-mode tables, four conditional Gaussian path laws and both oriented residuals')
    print(f'{weighted_graphs()} exact weighted Gaussian cut bounds and matching attainments; four odd-cycle fractional gaps')
    certificates, direct = compiled_controls()
    print(f'{certificates} compiled perfect-matching certificates and {direct} direct physical matching optimum')
