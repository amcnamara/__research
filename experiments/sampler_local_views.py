"""Signed SAT sources, exact finite controls, and a DIMACS example for the spin sampler."""

import argparse
from collections import Counter, deque
from fractions import Fraction
from itertools import product
from math import comb


def mgg_edges(side):
    """Four forward permutations give the undirected multigraph. Retain parallel edges."""
    edges = []
    for x, y in product(range(side), repeat=2):
        source = x * side + y
        for a, b in ((x + 2*y, y), (x + 2*y + 1, y),
                     (x, y + 2*x), (x, y + 2*x + 1)):
            target = (a % side) * side + b % side
            if source != target:
                edges.append((source, target))
    return edges


def joined_edges(side):
    size = side**2
    internal = mgg_edges(side)
    matching = [(v, size + v) for v in range(0, size, 64)]
    return internal + [(size + u, size + v) for u, v in internal] + matching


def bit(word, vertex):
    return (word >> vertex) & 1


def half_torus(side):
    return sum(1 << (x * side + y) for x in range(side // 2) for y in range(side))


def signed_clauses(edges, potential):
    for u, v in edges:
        right = v + 1
        if bit(potential, u) != bit(potential, v):
            right = -right
        yield (-(u + 1), right, right)
        yield (u + 1, -right, -right)


def clause_fails(word, clause):
    return not any(bit(word, abs(literal) - 1) == (literal > 0) for literal in clause)


def gate_weight(selector, first, second, penalty):
    """Evaluate the four forbidden guard rows and the final padded clause directly."""
    forbidden = [(a, b, 1 - (a & b)) for a, b in product(range(2), repeat=2)]
    weight = 0
    for aux in range(2):
        wrong_rows = forbidden.count((selector, 1 - first, aux))
        final_fails = aux == 1 and second == 0
        weight += penalty ** (wrong_rows + final_fails)
    return weight


def check_gate_factors():
    cases = 0
    for penalty in (Fraction(1, 2**96), Fraction(1, 800), Fraction(1, 3)):
        agree = (1 + penalty) * (1 + penalty**2)
        ratio = 2 * penalty / (1 + penalty**2)
        for selector, x, y, sign in product(range(2), repeat=4):
            right = y ^ sign
            weight = (gate_weight(selector, 1 - x, right, penalty)
                      * gate_weight(selector, x, 1 - right, penalty))
            assert weight == agree * ratio**(selector and x != right)
            cases += 1
        assert ratio / (1 + ratio) == 2 * penalty / (1 + penalty)**2
    return cases


def check_signs_and_cuts():
    cases = 0
    for side, potentials in ((2, range(16)), (3, [0, 173, 511])):
        n = side**2
        edges = mgg_edges(side)
        for h in potentials:
            clauses = list(signed_clauses(edges, h))
            models = []
            for word in range(1 << n):
                defects = word ^ h
                cut = sum(bit(defects, u) != bit(defects, v) for u, v in edges)
                assert sum(clause_fails(word, clause) for clause in clauses) == cut
                small_side = min(defects.bit_count(), n - defects.bit_count())
                assert 20 * cut >= 9 * small_side
                if cut == 0:
                    models.append(word)
                cases += 1
            assert set(models) == {h, h ^ ((1 << n) - 1)}
    return cases


def check_shared_coins():
    """Each block of three outputs reads signs to its center, with one common random bit."""
    n, block = 12, 3
    groups = n // block
    errors = Counter()
    for h in range(1 << n):
        for coin in range(2):
            output = 0
            for v in range(n):
                center = v - v % block
                output |= (coin ^ bit(h, v) ^ bit(h, center)) << v
            errors[(output ^ h).bit_count()] += 1
    expected = {j * block: comb(groups, j) * 2**(n - groups + 1) for j in range(groups + 1)}
    assert errors == expected
    for z in (Fraction(1, 5), Fraction(2), Fraction(3, 4)):
        moment = sum(count * z**j for j, count in errors.items()) / (2**(n + 1))
        assert moment == ((1 + z**block) / 2)**groups
    return sum(errors.values())


def adjacency_and_reference(n, edges, signs):
    neighbors = [[] for _ in range(n)]
    for (u, v), sign in zip(edges, signs, strict=True):
        neighbors[u].append((v, sign))
        neighbors[v].append((u, sign))
    reference = {0: 0}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v, sign in neighbors[u]:
            target = reference[u] ^ sign
            if v not in reference:
                reference[v] = target
                queue.append(v)
            assert reference[v] == target
    assert len(reference) == n
    return [[v for v, _ in row] for row in neighbors], sum(x << v for v, x in reference.items())


def greedy_colors(neighbors, vertex_order):
    colors = {}
    for v in vertex_order:
        row = neighbors[v]
        used = {colors[u] for u in row if u in colors}
        colors[v] = next(c for c in range(len(row) + 1) if c not in used)
    assert all(colors[v] != colors[u] for v, row in enumerate(neighbors) for u in row)
    return colors


def color_order(neighbors):
    colors = greedy_colors(neighbors, range(len(neighbors)))
    return sorted(colors, key=colors.get)


def sweep_probability(word, reference, neighbors, order, ratio):
    defects = 0
    probability = Fraction(1)
    for v in order:
        row = neighbors[v]
        different = sum(bit(defects, u) for u in row)
        zero_weight = ratio**different
        one_weight = ratio**(len(row) - different)
        if bit(word ^ reference, v):
            probability *= one_weight / (zero_weight + one_weight)
            defects |= 1 << v
        else:
            probability *= zero_weight / (zero_weight + one_weight)
    return probability


def check_physical_bounds():
    # Squared rational comparisons avoid spectral square roots and floating point.
    assert (8 - 2 * Fraction(9, 20))**2 > 50
    assert 95 * Fraction(9, 20) > 42
    bridge_and_selectors = Fraction(101, 100) * Fraction(401, 400)
    numerator = bridge_and_selectors**16 * (1 + Fraction(1, 2**10))
    assert numerator**2 < 2 * Fraction(7, 8)**2
    assert 1 - Fraction(1, 32) - 2 * Fraction(7, 8)**16 > Fraction(1, 2)


def check_sweeps_and_example():
    n = 16
    h = half_torus(4)
    edges = mgg_edges(4)
    signs = [bit(h, u) ^ bit(h, v) for u, v in edges]
    neighbors, reference = adjacency_and_reference(n, edges, signs)
    assert reference in (h, h ^ ((1 << n) - 1))
    order = color_order(neighbors)
    ratio = Fraction(1, 2**95)
    assert sweep_probability(reference, reference, neighbors, order, ratio) > 1 - 64 * 8**9 * ratio

    # The complete proposal density from one color sweep on a signed nine-site instance.
    small_edges = mgg_edges(3)
    signs = [bit(173, u) ^ bit(173, v) for u, v in small_edges]
    small, ref = adjacency_and_reference(9, small_edges, signs)
    order = color_order(small)
    masses = [sweep_probability(word, ref, small, order, Fraction(1, 5)) for word in range(512)]
    assert all(mass > 0 for mass in masses) and sum(masses) == 1

    clauses = list(signed_clauses(edges, h))
    models = {word for word in range(1 << n) if not any(clause_fails(word, c) for c in clauses)}
    assert models == {h, h ^ ((1 << n) - 1)}
    local_word = 0
    for x, y in product(range(4), repeat=2):
        v = 4 * x + y
        image = 4 * ((x + 2*y + 1) % 4) + y
        assert (v, image) in edges
        local_word |= (bit(h, v) ^ bit(h, image)) << v
    assert all((local_word ^ model).bit_count() == 8 for model in models)
    uniform_hits = sum(min((word ^ model).bit_count() for model in models) <= n // 64
                       for word in range(1 << n))
    event_mass = Fraction(uniform_hits, 4 * (1 << n))
    assert event_mass == Fraction(1, 131072)
    assert Fraction(1, 4) / event_mass == 32768
    return len(clauses), event_mass


def check_joined_sweeps():
    physical_overhead = Fraction(101, 100) * Fraction(401, 400)
    assert Fraction(1, 5) - Fraction(12, 5 * 128) == Fraction(29, 160)
    assert 2**(95 * 29) > (2**14 * 4 * physical_overhead**32)**160
    examples = []
    for side in (8, 16):
        size = side**2
        n = 2 * size
        bridges = size // 64
        edges = joined_edges(side)
        neighbors, ref = adjacency_and_reference(n, edges, [0] * len(edges))
        assert ref == 0 and all(4 <= len(row) <= 9 for row in neighbors)
        mixed = ((1 << size) - 1) << size
        clauses = list(signed_clauses(edges, ref))
        assert sum(clause_fails(mixed, c) for c in clauses) == bridges
        for ordering in (range(n), reversed(range(n)), sorted(range(n), key=lambda v: len(neighbors[v]))):
            colors = greedy_colors(neighbors, ordering)
            sweep_order = sorted(colors, key=colors.get)
            for center, block in ((0, range(size, n)), ((1 << n) - 1, range(size))):
                first = [v for v in block if colors[v] == 0]
                assert 10 * len(first) >= size - bridges
                forced_degree = sum(len(neighbors[v]) for v in first)
                ratio = Fraction(1, 3)
                actual = sweep_probability(mixed, center, neighbors, sweep_order, ratio)
                assert actual <= ratio**forced_degree
        examples.append((n, len(clauses), bridges))
    return examples


def check_relative_orientations():
    # Use nonuniform proposals on anchored triangle configurations.
    triangle = [(0, 1), (1, 2), (2, 0)]
    ratio = Fraction(1, 5)
    representatives = list(range(0, 8, 2))
    def cut(word, edges):
        return sum(bit(word, u) != bit(word, v) for u, v in edges)

    def normalize(weights):
        total = sum(weights.values())
        return {key: value / total for key, value in weights.items()}

    def moment(target, proposal):
        return sum(mass**2 / proposal[key] for key, mass in target.items())

    region = normalize({z: ratio**cut(z, triangle) for z in representatives})
    qa = {z: Fraction(i + 1, 10) for i, z in enumerate(representatives)}
    qb = {z: qa[6 - z] for z in representatives}
    q_relative = {(a, b): qa[a] * qb[b] for a, b in product(representatives, repeat=2)}
    results = []
    for links in [[(0, 3)], [(0, 3), (1, 4)]]:
        edges = triangle + [(3 + u, 3 + v) for u, v in triangle] + links
        full = normalize({x: ratio**cut(x, edges) for x in range(64)})
        proposal = {}
        relative = Counter()
        for x, mass in full.items():
            a, b = x & 7, x >> 3
            za = a ^ (7 if a & 1 else 0)
            zb = b ^ (7 if b & 1 else 0)
            relative[za, zb] += mass
            j = cut(za | (zb << 3), links)
            orientation_mass = ratio**cut(x, links) / (ratio**j + ratio**(len(links) - j))
            proposal[x] = q_relative[za, zb] * orientation_mass / 2
        assert sum(proposal.values()) == 1
        assert moment(full, proposal) == moment(relative, q_relative)
        product_moment = moment(region, qa) * moment(region, qb)
        if len(links) == 1:
            assert moment(full, proposal) == product_moment
        else:
            assert any(relative[a, b] != region[a] * region[b] for a, b in q_relative)
        assert moment(full, proposal) <= 4 * ratio**(-2 * (len(links) // 2)) * product_moment
        results.append(len(full))
    return sum(results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    examples = parser.add_mutually_exclusive_group()
    examples.add_argument("--dimacs", type=int, metavar="EVEN_SIDE",
                          help="print the signed half-torus formula at an even side length of at least four")
    examples.add_argument("--joined-dimacs", type=int, metavar="SIDE",
                          help="print the two-expander equality formula at a positive multiple of eight")
    args = parser.parse_args()
    if args.dimacs is not None or args.joined_dimacs is not None:
        if args.dimacs is not None:
            side = args.dimacs
            if side < 4 or side % 2:
                parser.error("--dimacs needs an even side length of at least four")
            n, h, edges = side**2, half_torus(side), mgg_edges(side)
        else:
            side = args.joined_dimacs
            if side < 8 or side % 8:
                parser.error("--joined-dimacs needs a positive multiple of eight")
            n, h, edges = 2 * side**2, 0, joined_edges(side)
        print(f"p cnf {n} {2 * len(edges)}")
        for clause in signed_clauses(edges, h):
            print(*clause, 0)
    else:
        check_physical_bounds()
        print(f"Exact signed-gate cases: {check_gate_factors()}")
        print(f"Clause violation / expander cut comparisons: {check_signs_and_cuts()}")
        print(f"Read-three hidden-word and shared-coin cases: {check_shared_coins()}")
        clauses, mass = check_sweeps_and_example()
        print("Full-support nine-site sweep normalized on all 512 words.")
        print(f"16 sites, {clauses} clauses, q(E) = {mass}, physical C >= 32768.")
        for n, m, crossing in check_joined_sweeps():
            print(f"Joined sweep: {n} variables, {m} clauses, crossing edges = {crossing}, C > 2^{14*n - 2}.")
        print(f"Exact two-region orientation and moment checks on {check_relative_orientations()} words.")
