"""Exact controls for the signed pair residual and its cubic character tests."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from cyclic_guarded_source import aggregate, cost


def parity(mask):
    return mask.bit_count() % 2


def bit_indices(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return tuple(pivots.values())


def syndrome(word, rows):
    return sum(parity(word & row) << i for i, row in enumerate(rows))


def raw_controls():
    cases = assignments = switched = 0
    # Old clauses share their first pair, allowing exact signed cancellation.
    for u, v in product(range(8), repeat=2):
        tests = []
        for i, (sites, polarity) in enumerate((((0, 1, 2), u), ((0, 1, 3), v))):
            a, b, c = sites
            s, r = 4+i, 6+i
            tests.extend([((a, b, s), (polarity & 1, polarity >> 1 & 1, 0)),
                          ((s, c, r), (1, polarity >> 2, 0))])
        tests.extend([((6, 7, 8), (0, 1, z)) for z in (0, 1)])
        constant, edges = aggregate(tests)
        by_pair = {(a, b): (p, w) for a, b, p, w in edges}
        for s, sites in ((4, (0, 1, 2)), (5, (0, 1, 3))):
            assert all(by_pair[a, s][1] == 1 for a in sites)
        assert by_pair[6, 7] == (1, 2)
        assert all(b != 8 for a, b in by_pair)
        for gauge in (0, 101, 319, 511):
            transformed = [(sites, tuple(s ^ (gauge >> a & 1)
                                         for a, s in zip(sites, signs)))
                           for sites, signs in tests]
            base2, edges2 = aggregate(transformed)
            assert constant == base2
            assert edges2 == [(a, b, p ^ (gauge >> a & 1) ^ (gauge >> b & 1), w)
                              for a, b, p, w in edges]
            switched += 1
        for word in product((0, 1), repeat=9):
            violated = 0
            for sites, signs in tests:
                l, m, r = (word[a] ^ sign for a, sign in zip(sites, signs))
                violated += l == m == r
            assert constant + cost(word, edges) == len(tests) + 2*violated
            assignments += 1
        cases += 1
    for copies in range(3, 34):
        # Sharp K_3,k occurrence lower bound: K_2,k plus a third vertex
        # joined to two consecutive middle sites in one quadrilateral face.
        planar_edges = 2*copies + 2
        assert 3*copies - planar_edges == copies-2
        assert planar_edges == 2*(copies+3)-4
    return cases, assignments, switched


def collect(clauses):
    coefficients = Counter()
    for sites, forbidden in clauses:
        for subset in range(1, 8):
            mask = sum(1 << (1+sites[j]) for j in range(3) if subset >> j & 1)
            if parity(mask):
                mask |= 1  # common gauge site
            coefficients[mask] += (-1)**parity(subset & forbidden)
    quadratic = {a: c for a, c in coefficients.items() if c and a.bit_count() == 2}
    cubic = {a: c for a, c in coefficients.items() if c and a.bit_count() == 4}
    return quadratic, cubic


def component_masks(sites, quadratic):
    neighbors = [set() for _ in range(sites)]
    for pair in quadratic:
        a, b = bit_indices(pair)
        neighbors[a].add(b)
        neighbors[b].add(a)
    remaining = set(range(sites))
    result = []
    while remaining:
        stack = [remaining.pop()]
        component = 0
        while stack:
            v = stack.pop()
            component |= 1 << v
            for u in neighbors[v] & remaining:
                remaining.remove(u)
                stack.append(u)
        result.append(component)
    return result


def marked_polynomials(sites, quadratic):
    """Twice-per-edge scaled high-temperature expansion by boundary and degree."""
    values = Counter({(0, 0): 1})
    shift = sum(abs(c) for c in quadratic.values())
    for pair, c in quadratic.items():
        nxt = Counter()
        for (boundary, energy), count in values.items():
            for degree, sign in ((abs(c)+c, 1), (abs(c)-c, -1)):
                nxt[boundary, energy+degree] += count
                nxt[boundary ^ pair, energy+degree] += sign*count
        values = {key: count for key, count in nxt.items() if count}
    # Strip the common power of two exactly, keeping signed moment integers.
    return {(b, e-shift): (v << sites)//(1 << len(quadratic))
            for (b, e), v in values.items()}


def xor_selected(rows, selector):
    acc = 0
    for i in bit_indices(selector):
        acc ^= rows[i]
    return acc


def minimum_coset_cost(checks, weights):
    # dynamic programming over the parity-check syndromes with witness bits
    states = {0: (0, 0)}
    for j, weight in enumerate(weights):
        updates = {}
        col = syndrome(1 << j, checks)
        for b, (value, witness) in states.items():
            for bit in (0, 1):
                t = b ^ (col if bit else 0)
                new = (value + (1-2*bit)*weight, witness | (bit << j))
                if t not in updates or new < updates[t]:
                    updates[t] = new
        states = updates
    return states


def check_algorithm(n, clauses):
    sites = n+1
    quadratic, cubic = collect(clauses)
    marks = tuple(cubic)
    k = len(marks)
    comps = component_masks(sites, quadratic)
    columns = [syndrome(c, marks) for c in comps]
    orthogonal = basis(row for row in range(1 << k)
                       if all(parity(row & col) == 0 for col in columns))
    assert len(orthogonal) + len(basis(columns)) == k
    checks = [xor_selected(marks, row) for row in orthogonal]
    cubic_optima = minimum_coset_cost(orthogonal, list(cubic.values()))
    moments = marked_polynomials(sites, quadratic)
    direct_min = len(clauses)
    q_words = defaultdict(list)
    by_energy = Counter()
    for word in range(1 << sites):
        old = (word >> 1) ^ (((1 << n)-1) if word & 1 else 0)
        violations = sum(sum(((old >> site) & 1) << j for j, site in enumerate(scope)) == f
                         for scope, f in clauses)
        q = sum(c*(-1)**parity(word & pair) for pair, c in quadratic.items())
        c = sum(weight*(-1)**parity(word & mask) for mask, weight in cubic.items())
        assert 8*violations == len(clauses) + q+c
        direct_min = min(direct_min, violations)
        b = syndrome(word, checks)
        by_energy[b, q] += 1
        q_words[b, q].append(word)

    # Verify both sets of parity queries, including unreachable values,
    # against an independent enumeration of all gauge-lifted words.
    for rows in (checks, basis(marks)):
        direct = Counter()
        for (b, e), words in q_words.items():
            for word in words:
                direct[syndrome(word, rows), e] += 1
        masks = [xor_selected(rows, i) for i in range(1 << len(rows))]
        for e in {energy for _, energy in moments}:
            for b in range(1 << len(rows)):
                count = sum((-1)**parity(i & b)*moments.get((p, e), 0)
                            for i, p in enumerate(masks))
                assert count == (direct[b, e] << len(rows))

    optimum, best_b, best_q = min((q+cubic_optima[b][0], b, q)
                                  for b, q in by_energy)
    word = q_words[best_b, best_q][0]
    wanted = cubic_optima[best_b][1]
    difference = wanted ^ syndrome(word, marks)
    flip = next(xor_selected(comps, i) for i in range(1 << len(comps))
                if xor_selected(columns, i) == difference)
    word ^= flip
    assert syndrome(word, marks) == wanted
    assert sum(c*(-1)**parity(word & p) for p, c in quadratic.items()) == best_q
    assert optimum + len(clauses) == 8*direct_min
    return len(by_energy)


def check_affine_lines():
    # Every pair in F_3^3 belongs to one size-three affine line.
    points = list(product(range(3), repeat=3))
    labels = {p: i for i, p in enumerate(points)}
    lines = set()
    for i, j in combinations(range(len(points)), 2):
        k = labels[tuple((-a-b) % 3 for a, b in zip(points[i], points[j]))]
        lines.add(tuple(sorted((i, j, k))))
    n, m = len(points), len(lines)
    clauses = [(sites, 1 + (i % 7)) for i, sites in enumerate(sorted(lines))]
    q, cubes = collect(clauses)
    assert len(cubes) == m
    pair_terms = [c for mask, c in q.items() if not mask & 1]
    assert len(pair_terms) == 3*m and all(abs(c) == 1 for c in pair_terms)
    native_lower = m - 2*n + 4
    old_lower = 3*m - 3*n + 6
    assert (n, m, native_lower, old_lower) == (27, 117, 67, 276)
    return n, m, native_lower, old_lower


def source_controls():
    rng = Random(41)
    cases = entries = 0
    # On three old sites the entire quadratic graph is a subgraph of K4.
    for _ in range(64):
        clauses = [((0, 1, 2), rng.randrange(8)) for _ in range(rng.randrange(1, 16))]
        entries += check_algorithm(3, clauses)
        cases += 1
    # Two triangular sheets coupled only through pure cubic parity packets.
    for _ in range(32):
        clauses = []
        for scope in ((0, 1, 2), (3, 4, 5)):
            f = rng.randrange(8)
            clauses.extend([(scope, f), (scope, 7-f)])
        for cross in ((0, 1, 4), (1, 3, 5), (0, 2, 3)):
            target = rng.randrange(2)
            clauses.extend((cross, f) for f in range(8) if parity(f) != target)
        entries += check_algorithm(6, clauses)
        cases += 1
    for size in range(4, 85):
        columns = [sum(1 << ((i+j) % size) for j in range(3)) for i in range(size)]
        assert len(basis(columns)) == size - 2*(size % 3 == 0)
    return cases, entries


if __name__ == "__main__":
    print("Native signed instances, raw assignments, switches:", *raw_controls())
    print("Source instances, nonempty quadratic energy sectors:", *source_controls())
    print("Cyclic sheet-flip ranks checked:", 81)
    print("Affine sites, distinct lines, and both deletion lower bounds:", *check_affine_lines())
