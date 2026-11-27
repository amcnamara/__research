"""Exact controls for basic label lists on the annotated folded Not-2 verifier."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product


def cube(k):
    return list(product((-1, 1), repeat=k))


def all_folded(k):
    inputs = cube(k)
    for half in product((-1, 1), repeat=len(inputs) // 2):
        yield dict(zip(inputs, half + tuple(-s for s in reversed(half))))


def singleton(table, k):
    return tuple(
        Fraction(sum(out * x[i] for x, out in table.items()), len(table))
        for i in range(k)
    )


def rad(weights):
    return Fraction(sum(abs(sum(w * s for w, s in zip(weights, x)))
                        for x in cube(len(weights))), 2 ** len(weights))


def check_verifier(projection, slices):
    """Enumerate the full x, y and independent per-fibre reset at delta=1/2."""
    m, length = max(projection) + 1, len(projection)
    fibers = [tuple(j for j, a in enumerate(projection) if a == i) for i in range(m)]
    d = len(fibers[0])
    assert all(len(fiber) == d for fiber in fibers)
    reset_rate = Fraction(1, 2 * d)
    # Test tables depend on the two entries in the slice containing pi(j).
    folded = [(table, singleton(table, 2)) for table in all_folded(2)]
    # Marginalize only after constructing all right queries in the actual test.
    counts = [Counter() for _ in projection]
    for x, y in product(cube(m), cube(length)):
        before = tuple(-y[j] * x[a] for j, a in enumerate(projection))
        for resets in product(*[(-1,) + fiber for fiber in fibers]):
            new_y, z = list(y), list(before)
            weight = d ** resets.count(-1)
            for i, j in enumerate(resets):
                if j >= 0:
                    new_y[j] = z[j] = x[i]
            for j, a in enumerate(projection):
                coords = next(s for s in slices if a in s)
                sliced = tuple(x[i] for i in coords)
                counts[j][sliced, new_y[j], z[j]] += weight
    checks = 0
    for j, counts_j in enumerate(counts):
        a = projection[j]
        coords = next(s for s in slices if a in s)
        total = sum(counts_j.values())
        assert total == 2 ** (m + length) * (2 * d) ** m
        for table, coeff in folded:
            triple, rejected = 0, 0
            for (x, g, h), weight in counts_j.items():
                f = table[x]
                triple -= weight * f * g * h
                rejected += weight * ((f, g, h).count(-1) == 2)
            score = coeff[coords.index(a)]
            assert Fraction(triple, total) == (1 - reset_rate) * score
            assert Fraction(rejected, 3 * total) == (3 - reset_rate) * (1 - score) / 24
            checks += 1
    return checks, len(cube(m)) * len(cube(length)) * (d + 1) ** m


def check_extended_tests():
    controls, outcomes = 0, 0
    # One extra shared right question. Move the original question between the
    # two positions in the right answer, with either basic permutation.
    for basic, pos in product(permutations(range(2)), range(2)):
        projection = tuple(2 * basic[pair[pos]] + pair[1 - pos]
                           for pair in product(range(2), repeat=2))
        count, total = check_verifier(projection, ((0, 2), (1, 3)))
        controls += count
        outcomes += total
    # Fibres of size two, enumerate all six balanced basic projections.
    for basic in set(permutations((0, 0, 1, 1))):
        count, total = check_verifier(basic, ((0, 1),))
        controls += count
        outcomes += total
    return controls, outcomes


def mean_score(edges, coeffs, h):
    return sum(w * coeffs[u][pi[h[v]]] for u, v, pi, w in edges) / sum(e[3] for e in edges)


def best_dictionary(edges, coeffs):
    return tuple(max(range(3), key=lambda b: sum(
        w * coeffs[u][pi[b]] for u, v, pi, w in edges if v == question
    )) for question in range(2))


def list_template(domain, tie):
    table = {}
    for x in cube(3):
        s = sum(x[i] for i in domain)
        table[x] = (1 if s > 0 else -1) if s else tie * x[min(domain)]
    return singleton(table, 3)


def check_games():
    labels = tuple(range(3))
    lists = [tuple(i for i in labels if mask & 1 << i) for mask in range(1, 8)]
    templates = {(s, t): list_template(s, t) for s in lists for t in (-1, 1)}
    all_coeffs = list(product([singleton(f, 3) for f in all_folded(3)], repeat=2))
    dictionaries = list(product(labels, repeat=2))
    identity, rotate = labels, (1, 2, 0)
    n_dictionary, n_best, n_lists, n_lp = 0, 0, 0, 0
    for last in permutations(labels):
        edges = ((0, 0, identity, 1), (0, 1, rotate, 3),
                 (1, 0, rotate, 2), (1, 1, last, 1))
        weight = sum(e[3] for e in edges)
        candidates = {h: [] for h in dictionaries}
        for coeffs in all_coeffs:
            scores = [mean_score(edges, coeffs, h) for h in dictionaries]
            assert mean_score(edges, coeffs, best_dictionary(edges, coeffs)) == max(scores)
            for h, score in zip(dictionaries, scores):
                candidates[h].append(score)
            n_best += 1
        for h in dictionaries:
            rows = [[sum(w for i, v, pi, w in edges if i == u and pi[h[v]] == a)
                     for a in labels] for u in range(2)]
            optimum = sum(rad(row) for row in rows) / weight
            assert max(candidates[h]) == optimum
            outer = Fraction(sum(max(row) for row in rows), weight)
            assert outer <= optimum and optimum ** 2 <= outer
            n_dictionary += 1
        for domains in product(lists, repeat=2):
            tables = [tuple(templates[s, tie] for s in domains) for tie in (-1, 1)]
            attained = max(mean_score(edges, c, best_dictionary(edges, c)) for c in tables)
            for h in dictionaries:
                covered = sum(w * rad((1,) * len(domains[u])) / len(domains[u])
                              for u, v, pi, w in edges if pi[h[v]] in domains[u]) / weight
                assert attained >= covered
                by_ties = sum(mean_score(edges, c, h) for c in tables) / 2
                assert by_ties == covered
                n_lists += 1
        # Exhaust all right marginals of denominator three and retain edgewise
        # consistent pairs; this includes nonintegral and planted solutions.
        distributions = [p for p in product(range(4), repeat=3) if sum(p) == 3]
        for ys in product(distributions, repeat=2):
            xs = {}
            for u, v, pi, _ in edges:
                pushed = tuple(sum(ys[v][b] for b in labels if pi[b] == a) for a in labels)
                if xs.setdefault(u, pushed) != pushed:
                    break
            else:
                coeffs = []
                for u in range(2):
                    p = xs[u]
                    table = {}
                    for x in cube(3):
                        z = sum(a * b for a, b in zip(p, x))
                        table[x] = (1 if z > 0 else -1) if z else x[0]
                    coeffs.append(singleton(table, 3))
                expected = sum(w * rad(xs[u]) for u, _, _, w in edges) / (3 * weight)
                assert mean_score(edges, coeffs, best_dictionary(edges, coeffs)) >= expected
                n_lp += 1
    return n_dictionary, n_best, n_lists, n_lp


def check_gram_anchors():
    # Enumerate all balanced pairs of partitions of a six-atom probability space.
    # The two question families use separate copies of each basic partition
    # on the right with identity projection, an exactly feasible Gram.
    labels = range(3)
    atoms = range(6)
    fixed = (0, 0, 1, 1, 2, 2)
    checked = 0
    for other in set(permutations(fixed)):
        partitions = (fixed, other)
        gram = {(q, b, u, a): Fraction(sum(partitions[q][t] == b
                                            and partitions[u][t] == a for t in atoms), 6)
                for q, b, u, a in product(range(2), labels, range(2), labels)}
        # In the probability space each column is an indicator / sqrt(6).
        H = [[Fraction(sum(p[t] == p[s] for p in partitions), 12)
              for t in atoms] for s in atoms]
        purity = sum(H[i][j] ** 2 for i, j in product(atoms, repeat=2))
        categorized, score = 0, 0
        for q, b, u in product(range(2), labels, range(2)):
            conditional = [3 * gram[q, b, u, a] for a in labels]
            assert sum(conditional) == 1
            categorized += sum(x * x for x in conditional) / 12
            score += rad(conditional) / 12
        assert score >= categorized == 3 * purity
        checked += 1
    return checked


if __name__ == "__main__":
    verifier, outcomes = check_extended_tests()
    dictionaries, responses, lists, marginals = check_games()
    anchors = check_gram_anchors()
    print(f"{outcomes:,} full inner-test outcomes, {verifier} folded raw/parity identities")
    print(f"{dictionaries} dictionary optima, {responses:,} public best responses, "
          f"{lists:,} list comparisons, {marginals} consistent LP marginals, {anchors} uniform Gram-anchor checks")
