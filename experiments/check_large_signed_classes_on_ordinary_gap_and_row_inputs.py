"""Replay the cube-root passing algorithm, the square-root readout boundary and both printed reductions."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import acos, comb, erf, isqrt, log, pi, sqrt
from random import Random

from finite_signed_triangle_rounding import conditional_hyperplane, hyperplane_word, ldlt_or_direction, normal_quadrature, triangle_gram
from large_signed_classes_on_ordinary_gap_and_row_inputs import (
    cubic_pass, full_cubic_lift, nae_latin_lift, pinned_triangles, split_pairs,
)
from native_reprint_of_robust_matching_losses import excess, raw_parity_rows
from positive_wire_contraction_for_the_robust_row_mean import recover_source
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_population_classes_on_robust_row_inputs import loss, population_coefficients, recognize, solve


def corners(sites):
    return [tuple(x if not b else -x for x, b in zip(sites, bits)) for bits in product((0, 1), repeat=3)]


def nae_bad(tri, word):
    return len({word[abs(lit)] ^ (lit < 0) for lit in tri}) == 1


def pair_controls():
    pairs = pins = 0
    for even, odd in product(corners((1, 2, 3)), repeat=2):
        if (sum(x < 0 for x in even)-sum(x < 0 for x in odd)) % 2 == 0:
            continue
        rows = (even, odd[::-1])
        fixed, (tri,), root = split_pairs(rows)
        assert not fixed
        for bits in product((0, 1), repeat=4):
            word = dict(enumerate(bits, 1))
            physical = {i: word[i] ^ word[root] for i in (1, 2, 3)}
            cost = loss(rows, physical)
            assert cost == nae_bad(tri, word)
            pairs += 1
            for mask in range(8):
                fixed_bits = {i: x for i, x in physical.items() if mask >> (i-1) & 1}
                residual = pinned_triangles((tri,), fixed_bits, root)
                assert cost == (1 if residual is None else sum(nae_bad(t, word) for t in residual))
                pins += 1
    return pairs, pins


def gram_controls():
    rng = Random(24117)
    decompositions = systems = hyperplanes = exact_cuts = 0
    max_steps = 0
    for n in range(2, 8):
        for _ in range(12):
            a = [[F(rng.randrange(-5, 6), 4) for _ in range(n)] for _ in range(n)]
            g = [[a[i][j]+a[j][i]+(rng.randrange(3*n) if i == j else 0) for j in range(n)] for i in range(n)]
            factor, d = ldlt_or_direction(g)
            if d is None:
                lower, diagonal = factor
                assert all(t > 0 for t in diagonal)
                assert g == [[sum(lower[i][k]*lower[j][k]*diagonal[k] for k in range(n))
                              for j in range(n)] for i in range(n)]
            else:
                assert any(d) and sum(g[i][j]*d[i]*d[j] for i in range(n) for j in range(n)) <= 0
            decompositions += 1
        for _ in range(4):
            planted = {i: rng.randrange(2) for i in range(1, n+1)}
            tris = []
            while len(tris) < 2*n:
                tri = tuple(rng.choice((-1, 1))*rng.randint(1, n) for _ in range(3))
                if not nae_bad(tri, planted):
                    tris.append(tri)
            vectors, steps = triangle_gram(tris)
            assert vectors
            max_steps = max(max_steps, steps)
            score = 0
            for tri in tris:
                for x, y in combinations(tri, 2):
                    a, b = vectors[abs(x)], vectors[abs(y)]
                    dot = sum(i*j for i, j in zip(a, b)) / sqrt(sum(i*i for i in a)*sum(j*j for j in b))
                    score += acos(max(-1, min(1, dot*(1 if x*y > 0 else -1))))/pi
            assert score >= 1.65*len(tris)
            for _ in range(3):
                word = hyperplane_word(vectors, rng)
                assert word.keys() == vectors.keys()
                hyperplanes += 1
            systems += 1
    for n in range(2, 5):
        for k in (1, 2, 3, 4):
            vectors = {v: tuple(rng.randint(-4, 4) for _ in range(n)) for v in range(1, n+1)}
            triangles = [tuple(rng.randint(1, n)*rng.choice((-1, 1)) for _ in range(3)) for _ in range(6)]
            for v in vectors:
                triangles.append((v, -v, 1))
            atoms = [2*j-k for j in range(k+1) for _ in range(comb(k, j))]
            best = conditional_hyperplane(vectors, triangles, atoms)
            bad = sum(nae_bad(t, best) for t in triangles)
            weighted = 0
            for indices in product(range(k+1), repeat=n):
                w = {v: int(sum(a*(2*j-k) for a, j in zip(row, indices)) < 0) for v, row in vectors.items()}
                mass = 1
                for j in indices:
                    mass *= comb(k, j)
                weighted += mass*sum(nae_bad(t, w) for t in triangles)
                exact_cuts += 1
            assert bad * 2**(k*n) <= weighted
    quantile_checks = 0
    for n in (1, 2, 4, 8, 16, 32):
        mesh = 4096*(n+1)
        sigma = 1/sqrt(-2*mesh**2*log(1-1/(2*mesh**2)))
        atoms = normal_quadrature(n)
        assert len(atoms) & (len(atoms)-1) == 0
        cumulative = 0
        for value, multiplicity in sorted(Counter(atoms).items()):
            normal_cdf = (1+erf(value/mesh/sigma/sqrt(2)))/2
            assert max(abs(normal_cdf-cumulative/len(atoms)),
                       abs(normal_cdf-(cumulative+multiplicity)/len(atoms))) <= 10/mesh+1/len(atoms)
            cumulative += multiplicity
            quantile_checks += 1
    return decompositions, systems, max_steps, hyperplanes, exact_cuts, quantile_checks


def passage_controls():
    rng = Random(924)
    controls = words = 0
    for n in (4, 6, 8):
        for mixed in (False, True):
            witness = {i: rng.randrange(2) for i in range(1, n+1)}
            rows = []
            while len(rows) < 4*n:
                tri = tuple(v*rng.choice((1, -1)) for v in rng.sample(range(1, n+1), 3))
                if not nae_bad(tri, witness):
                    rows.extend((tri, tuple(-v for v in tri)))
            if mixed:
                extra = next(t for t in corners((1, 2, 3)) if not loss((t,), witness))
                rows.append(extra)
            for deterministic in (False, True):
                word = cubic_pass(rows, coins=rng, deterministic=deterministic)
                assert word is not None and 32*loss(rows, word) < 3*len(rows)
                words += 1
            if mixed:
                assert cubic_pass(rows, class_budget=0) is None
            controls += 1
    # Every scope here is visible in the print. Summing four corners leaves only a unary term.
    for n in (9, 18):
        rows = []
        for a, b, c in combinations(range(1, n+1), 3):
            rows.extend(row for row in corners((a, b, c)) if row[0] > 0)
        solution = solve(rows)
        assert all(len(kind) == 1 for kind in population_coefficients(rows, solution.classes))
        assert solution.peak <= n+1 and solution.lower == solution.upper == 0
        assert len(solution.classes.members) >= n-2
    return controls, words


def native_counts(clauses):
    fresh = max(abs(v) for row in clauses for v in row)+1
    occ = Counter()
    gates = 0
    for row in clauses:
        below = []
        for x in row:
            if x > 0:
                occ.update((0, x, 0, x, fresh, fresh))
                below.append(fresh)
                fresh += 1
                gates += 1
            else:
                below.append(-x)
        a, b, c = below
        occ.update((0, a, 0, b, fresh, fresh))
        occ.update((0, fresh, 0, c, 0, 0))
        gates += 2
        fresh += 1
    return gates, 496*gates + 624*sum((1+isqrt(k-1))**2 for k in occ.values())


def representative_mean(tris, copies, word):
    score = 0
    for tri in tris:
        for labels in product(range(copies), repeat=3):
            bits = [word[(abs(v)-1)*copies+i+1] ^ (v < 0) for v, i in zip(tri, labels)]
            score += len(set(bits)) == 1
    return F(score, copies**3)


def reduction_controls():
    rng = Random(71823)
    latin_words = cubic_words = truth_gadgets = raw = 0
    all_corners = corners((1, 2, 3))
    for row in all_corners:
        for bits in product(range(2), repeat=4):
            word = dict(enumerate(bits, 1))
            costs = [sum(nae_bad(t, {**word, 5: h}) for t in ((row[0], row[1], 5), (-5, row[2], 4)))
                     for h in (0, 1)]
            assert min(costs) == loss((row,), {i: word[i]^word[4] for i in (1, 2, 3)})
            truth_gadgets += 1
        copies = 2
        latin = tuple(nae_latin_lift((row,), copies))
        tris = ((row[0], row[1], 5), (-5, row[2], 4))
        assert not split_pairs(latin)[0]
        for mask in range(1024):
            word = {i: mask >> (i-1) & 1 for i in range(1, 11)}
            assert loss(latin, word) == copies**2*representative_mean(tris, copies, word)
            latin_words += 1
        cubics = tuple(full_cubic_lift((row,), copies))
        for bits in product((0, 1), repeat=6):
            word = dict(enumerate(bits, 1))
            expected = sum(loss((row,), {v: word[(v-1)*copies+j+1] for v, j in enumerate(labels, 1)})
                           for labels in product(range(copies), repeat=3))
            assert loss(cubics, word) == expected
            cubic_words += 1
    sizes = []
    for formula, base_min in ((all_corners[:1], 0), (all_corners, 1)):
        for t in (1, 2, 3, 5):
            src = tuple(nae_latin_lift(formula, t))
            model = recognize(src)
            assert not split_pairs(src)[0] and min(map(len, model.members)) >= t
            assert all(len(kind) < 3 for kind in population_coefficients(src, model))
            sol = solve(src)
            assert sol.lower == sol.upper == t*t*base_min
            m = len(src)
            gates, rows = native_counts(src)
            assert 8480*m <= rows <= 39920*m
            threshold = F(4*gates, rows) + F(m, 40*rows)
            slack = F(1, 2**22)
            if base_min:
                assert F(4*gates+2*sol.lower, rows)-slack > threshold
            else:
                assert F(4*gates, rows)+F(2*m, 497*rows)+F(1, 2**123)+slack < threshold
            if not base_min and t == 1:
                lift = RobustMatchingLift(src, 13)
                assert len(lift.gates) == gates and 4*len(lift.base) == rows
                parsed, g2, s2 = recover_source(raw_parity_rows(lift))
                assert (g2, s2) == (gates, rows)
                word = cubic_pass(parsed, coins=rng)
                rebuilt = RobustMatchingLift(parsed, 13)
                assert excess(lift, rebuilt.encode(word)) == 2*loss(parsed, word) == 0
                raw += rows
            sizes.append((m, min(map(len, model.members)), sol.upper, rows))
    return truth_gadgets, latin_words, cubic_words, raw, sizes


if __name__ == "__main__":
    print("Paired rows and pinned word identities", pair_controls())
    print("Rational Gram checks, systems, max updates, finite draws and exhaustive cuts", gram_controls())
    print("Passing sources and verified named words", passage_controls())
    print("Logical gadgets, mixed Latin and full-cubic words, actual numbered rows and size controls", reduction_controls())
