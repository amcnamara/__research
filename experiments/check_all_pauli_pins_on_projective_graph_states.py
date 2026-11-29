"""Check signed Pauli feasibility against literal partial contraction of the graph tensor."""

from itertools import combinations, product
from math import prod
from random import Random

from all_pauli_pins_on_projective_graph_states import (
    adjacency, cubic_backbone, eigenbra, pauli_pins_pass, stabilizer_support_and_sign,
)
from check_integer_counts_from_cube_root_prime_scores import satisfied, witness_score
from projective_scores_on_parity_share_paths import parity_path_rows


def graph_signs(graph):
    signs = []
    for word in range(1 << len(graph)):
        twice_edges = sum((word & row).bit_count() for i, row in enumerate(graph) if word >> i & 1)
        signs.append((-1) ** (twice_edges // 2))
    return signs


def partial_tensor(prime, signs, weights, pins):
    retained = sum(1 << i for i, (axis, _) in enumerate(pins) if axis is None)
    coefficients = {}
    for word, sign in enumerate(signs):
        value = sign
        for i, (axis, _) in enumerate(pins):
            if axis is not None:
                value *= weights[i][word >> i & 1]
        key = word & retained
        coefficients[key] = (coefficients.get(key, 0) + value) % prime
    return any(coefficients.values())


def check_path():
    rng = Random(8841)
    cases = caught_by_mixed = missed = 0
    for sites, prime, exhaust in ((3, 3, True), (3, 5, True), (3, 7, True),
                                  (3, 13, True), (5, 5, False), (5, 13, False),
                                  (7, 7, False), (7, 17, False)):
        edges = (sites - 1) // 2
        syndrome = [1 - i % 2 for i in range(edges)]
        graph = adjacency(sites, [(i, i+1) for i in range(sites-1)])
        signs = graph_signs(graph)
        rows = parity_path_rows(syndrome)
        old = [w for w in range(1 << sites) if satisfied(w, rows)]
        points = [(1, x) for x in range(prime)] + [(0, 1)]
        vectors = product(points, repeat=sites) if exhaust else (rng.choices(points, k=sites) for _ in range(300))
        for original in vectors:
            weights = list(original)
            for i, bit in enumerate(syndrome):
                a, b = weights[2*i+1]
                weights[2*i+1] = ((a+b) % prime, (-1)**bit * (a-b) % prime)
            pins = [eigenbra(prime, point) for point in weights]
            passed = pauli_pins_pass(graph, pins)
            assert passed == partial_tensor(prime, signs, weights, pins)
            actual = sum(sign * prod(pair[w >> i & 1] for i, pair in enumerate(weights))
                         for w, sign in enumerate(signs)) % prime
            assert actual == (1 << edges) * witness_score(old, original, prime) % prime
            assert passed or actual == 0
            if prime in (3, 5):
                assert all(axis is not None for axis, _ in pins)
                assert passed == bool(actual)
            if not passed:
                controls = []
                for swap in (0, 1):
                    subset = [pin if pin[0] == ("Z", "X")[(i+swap) % 2] else (None, 1)
                              for i, pin in enumerate(pins)]
                    controls.append(pauli_pins_pass(graph, subset))
                caught_by_mixed += all(controls)
            missed += passed and actual == 0
            cases += 1
    assert caught_by_mixed and missed
    return cases, caught_by_mixed, missed


def check_cubic_graphs():
    triples = small_centers = 0
    for length in (2, 5):
        graph = cubic_backbone(length)
        n = len(graph)
        assert n == 12*length + 22 and all(row.bit_count() == 3 for row in graph)
        for i, j in combinations(range(n), 2):
            common = (graph[i] & graph[j]).bit_count()
            assert common <= 1 and not (graph[i] >> j & 1 and common)
        for k in range(1, 4):
            for chosen in combinations(range(n), k):
                mask = sum(1 << i for i in chosen)
                support, _ = stabilizer_support_and_sign(graph, mask)
                assert support.bit_count() >= 4
                if k == 1:
                    assert support.bit_count() == 4
                if k == 3:
                    a, b, c = (graph[i] & ~mask for i in chosen)
                    assert len({0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c}) == 8
                    triples += 1
                small_centers += 1
    return triples, small_centers


def check_backbone_pairs():
    trials = 0
    for prime in (3, 5, 7, 13):
        points = [(1, x) for x in range(prime)] + [(0, 1)]
        k = len(points)
        # A decoration conditional on its port contributes these two scalar coefficients.
        statuses = ((1, 1), (2, 1), (0, 1), (1, 0), (0, 0))
        for first, second, (x, y) in product(statuses, statuses, points):
            killed = 0
            for (a, b), (c, d) in product(points, repeat=2):
                u = (x+y)*a*first[0]
                v = (x-y)*b*first[1]
                if (u+v)*c*second[0] % prime == 0 and (u-v)*d*second[1] % prime == 0:
                    killed += 1
            assert killed >= 2
            if all(first) and all(second):
                assert killed == (k if (x+y)*(x-y) % prime == 0 else 2)
            trials += 1
    return trials


if __name__ == "__main__":
    print("Literal partial contractions, added mixed catches and surviving zeros", check_path())
    print("Independent three-site cuts and small stabilizer centers", check_cubic_graphs())
    print("Decorated two-site transition controls", check_backbone_pairs())
