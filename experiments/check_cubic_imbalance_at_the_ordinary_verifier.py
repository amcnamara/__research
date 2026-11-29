"""Score the original words and independently check the mixed-angle guarantee and both boundaries."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import acos, cos, erf, pi, sin, sqrt
from random import Random

from cubic_imbalance_extremal_sources import (
    covariance_chain, curve_scope_lift, exact_density_print, perfect_block_words,
)
from mixed_nae_rounding_at_the_original_clause_cutoff import (
    GaussianQuantiles, conditional_mixed_word, constraints, feasible_vectors, gram_inequalities,
    mixed_pass, partial_quadratic_print, passing_margin, rounded_word, tri_bad_interval,
)
from native_reprint_of_robust_matching_losses import excess, raw_parity_rows
from positive_wire_contraction_for_the_robust_row_mean import recover_source
from preparing_biased_sections_through_random_cluster_bonds import coefficients
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_population_classes_on_robust_row_inputs import loss


def bad(row, word):
    return len({word[abs(v)]^(v < 0) for v in row}) == 1


def signed(bits):
    return tuple(x if b == 0 else -x for x, b in enumerate(bits, 1))


def decomposition_controls():
    corners = tuple(signed(b) for b in product((0, 1), repeat=3))
    words = totals = 0
    for mask in range(1, 256):
        source = [c for i, c in enumerate(corners) if mask >> i & 1]
        tests, root = constraints(source)
        assert sum(len(t) == 4 for t in tests) == sum(abs(v) for k, v in coefficients(source).items() if len(k) == 3)
        for bits in product((0, 1), repeat=4):
            word = dict(enumerate(bits, 1))
            old = {i: word[i]^word[root] for i in (1, 2, 3)}
            assert sum(bad(t, word) for t in tests) == loss(source, old)
            words += 1
        totals += len(tests)
    return words, totals


def angle_controls():
    p = 1-3*acos(-1/3)/(2*pi)
    for s in (2, 4, 8, 16):
        lo, hi = tri_bad_interval(s)
        assert lo <= hi and float(lo)-1e-15 <= p <= float(hi)+1e-15
    threshold = (3/32-p/2)/(1/8-p/2)
    good = 0
    for m in range(1, 320):
        for d in range(m % 2, m+1, 2):
            certified = passing_margin(m, d)
            assert (certified is not None) == (d/m < threshold)
            if certified is not None:
                gap = 3/32-((m-d)*p/2+d/8)/m
                assert gap/2-1e-14 < certified <= gap+1e-14
            good += 1
    triples = 0
    for denominator in (8, 32, 256):
        for a in range(denominator+1):
            for b in range(denominator-a+1):
                x = [v/denominator for v in (a, b, denominator-a-b)]
                actual = 1-sum(acos(2*t-1) for t in x)/(2*pi)
                assert actual <= p+1e-14
                triples += 1
    names, tests = gram_inequalities([(1, 2, 3, 4)])
    gram = [[(1 if (i//2 == j//2) else F(-1, 2)) for j in range(4)] for i in range(4)]
    assert sum(gram[i][j] for i, j in combinations(range(4), 2)) == 0
    assert max(sum(s*gram[i][j] for i, j, s in terms) for terms, _ in tests) == 1
    assert abs(1-acos(-1/2)/pi-1/3) < 1e-14
    return good, triples, threshold


def quantile_controls():
    checks = exhaustive = 0
    rng = Random(1393)
    for bound in (16, 128, 512, 2**20, 2**40):
        grid = GaussianQuantiles(bound)
        ids = range(grid.mesh) if bound <= 512 else sorted({0, grid.mesh-1, *(rng.randrange(grid.mesh) for _ in range(64))})
        for i in ids:
            k = grid.quantile(i)
            cut = (2*i+1-grid.mesh)*grid.mass
            assert grid.mesh*grid.integral(k-1) < cut <= grid.mesh*grid.integral(k)
            assert abs((1+erf(k/grid.mesh/sqrt(2)))/2-(i+0.5)/grid.mesh) <= 8/grid.mesh+1e-15
            checks += 1
    for n in (2, 3, 4):
        for atoms in ((-1, 1), (-1, 0, 0, 1), (-2, -1, 0, 1, 2)):
            vecs = {v: tuple(rng.randrange(-2, 3) for _ in range(n)) for v in range(1, 6)}
            tests = [tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, 6), t))
                     for t in (3, 4, 3, 4, 4, 3)]
            selected = conditional_mixed_word(vecs, tests, atoms)
            avg = 0
            for normal in product(atoms, repeat=n):
                avg += sum(bad(t, rounded_word(vecs, normal)) for t in tests)
                exhaustive += 1
            assert len(atoms)**n*sum(bad(t, selected) for t in tests) <= avg
    return checks, exhaustive


def construction_controls():
    rng = Random(91771)
    checked = actual = local = 0
    max_error = 0
    for size in (2, 4, 7):
        rows, _, _ = covariance_chain([3, 4]*size, 1)
        # Add complete opposite pairs to enter the constructive regime even after bridge rows.
        pairs = [r for r in rows if tuple(-x for x in r) in rows]
        rows = rows + pairs*2
        tests, root = constraints(rows)
        margin = passing_margin(len(rows), sum(len(t) == 4 for t in tests))
        vec, steps = feasible_vectors(tests, margin, step_cap=2000)
        assert vec and steps > 0
        for det in (False, True):
            w = mixed_pass(rows, coins=rng, deterministic=det)
            assert w is not None and 32*loss(rows, w) < 3*len(rows)
            checked += 1
    rows = ((1, 2, 3), (-1, -2, -3), (-1, 2, 4))
    for phase in (0, 3, 13):
        old = tuple(tuple(-v if phase >> (abs(v)-1) & 1 else v for v in row) for row in rows)
        lift = RobustMatchingLift(old, 13)
        parsed, _, count = recover_source(raw_parity_rows(lift))
        word = mixed_pass(parsed, coins=rng)
        rebuilt = RobustMatchingLift(parsed, 13)
        assert word is not None and excess(lift, rebuilt.encode(word)) == 2*loss(parsed, word)
        assert 16*excess(lift, rebuilt.encode(word)) < 3*len(old)
        actual += count
    for r in (3, 4):
        patterns = [x for x in product((-1, 1), repeat=r) if len(set(x)) == 2]
        tests = gram_inequalities([tuple(range(1, r+1))])[1]
        for values in product(range(5), repeat=(3 if r == 3 else 4)):
            weights = values + tuple([0]*(len(patterns)-len(values)))
            if not sum(weights):
                continue
            for terms, rhs in tests:
                lhs = sum(weight*sum(s*v[i]*v[j] for i, j, s in terms) for v, weight in zip(patterns, weights))
                assert lhs <= sum(weights)*rhs
                max_error = max(max_error, lhs-sum(weights)*rhs)
                local += 1
    return checked, actual, local, max_error


def sharpness_controls():
    events = coordinates = 0
    for types, width in (([3, 4], 1), ([3, 4, 3], 2), ([4, 4, 3], 1)):
        rows, blocks, bridges = covariance_chain(types, width)
        assert len(rows) == len(set(rows))
        names = sorted({abs(x) for row in rows for x in row})+[max(abs(x) for row in rows for x in row)+1]
        counts = Counter()
        groups = {v: (b, j) for b, parts in enumerate(blocks) for j, part in enumerate(parts) for v in part}
        for old in perfect_block_words(types, blocks, bridges):
            assert loss(rows, old) == 0
            for root in (0, 1):
                w = {**{v: x^root for v, x in old.items()}, names[-1]: root}
                for i, j in combinations(names, 2):
                    counts[i, j] += 1 if w[i] == w[j] else -1
                events += 1
        mass = 2
        for r in types:
            mass *= 6 if r == 3 else 4
        for i, j in combinations(names, 2):
            expected = F(0)
            if i in groups and j in groups and groups[i][0] == groups[j][0]:
                b, a = groups[i]
                if a == groups[j][1]:
                    expected = 1
                elif types[b] == 3:
                    expected = -F(1, 3)
            assert F(counts[i, j], mass) == expected
            coordinates += 1
    counts = []
    p, _ = tri_bad_interval(12)
    for b, c, q, k in ((1, 4, 8, 10**6), (1, 8, 4, 10**5), (3, 10, 16, 10**8)):
        m = k*(q**3*(2*b+c)+b+c)-1
        d = k*(q**3*c+b+c)-1
        margin = k*(b*p+F(c, 8))-F(3*m, 32*q**3)
        bound = 2*margin**2/(k*(b+c))
        assert margin > 0 and bound > 1
        counts.append((b, c, q, d/m, float(bound)))
    return events, coordinates, counts


def hardness_controls():
    identities = 0
    for bits in product((0, 1), repeat=3):
        for row in [signed(v) for v in product((0, 1), repeat=3)]:
            old = dict(enumerate(bits, 1))
            expected = loss((row,), old)
            for t, s in ((0, 1), (1, 1), (8, 1), (9, 1), (1, 2)):
                output = tuple(partial_quadratic_print((row,), t, s))
                fresh = sorted({abs(v) for c in output for v in c}-{1, 2, 3})
                minimum = min(loss(output, {**old, **dict(zip(fresh, z))}) for z in product(range(2), repeat=len(fresh)))
                assert minimum == (t+s)*expected
                tris, _ = constraints(output)
                assert sum(len(c) == 4 for c in tris) == t
                assert len(output)+3*t == 4*(t+s)
                identities += 1
    rng = Random(9377)
    base = [(1, 2, 3), (3, -2, -1), (2, 3, 4)]
    expanded = tuple(curve_scope_lift(base, 3))
    assert len(expanded) == 3*3**5 == len({tuple(sorted(map(abs, r))) for r in expanded})
    sharp = 0
    for _ in range(192):
        bits = {i: rng.randrange(2) for i in range(1, 37)}
        density = {i: F(sum(bits[(i-1)*9+j] for j in range(1, 10)), 9) for i in range(1, 5)}
        expected = 0
        for row in base:
            term = 1
            for v in row:
                term *= density[abs(v)] if v < 0 else 1-density[abs(v)]
            expected += term
        deviation = F(loss(expanded, bits), len(expanded))-expected/len(base)
        assert 64*3*deviation**2 <= 1
        sharp += 1
    gauss = 0
    for p in (3, 5, 7, 11, 13):
        for a, b in product(range(p), repeat=2):
            parts = [2*pi*(a*u+b*u*u)/p for u in range(p)]
            magnitude = sum(map(cos, parts))**2+sum(map(sin, parts))**2
            assert abs(magnitude - (p if b else (0 if a else p*p))) < 1e-8
            gauss += 1
    sides = []
    for t, s in ((8, 1), (9, 1), (17, 2)):
        rows = tuple(exact_density_print(expanded, t, s))
        tests, _ = constraints(rows)
        d = sum(len(test) == 4 for test in tests)
        assert len(rows) == len(set(rows)) == (t+4*s)*len(expanded)
        assert d == t*len(expanded)
        sides.append((len(rows), d, F(d, len(rows))))
    return identities, len(expanded), sharp, gauss, sides


if __name__ == "__main__":
    print("All signed supports, old words and paired tests", decomposition_controls())
    print("Strict classifications, ternary angles and critical fraction", angle_controls())
    print("Certified normal quantiles and exhaustive suffix choices", quantile_controls())
    print("Constructed passes, numbered parity rows and feasible local moments", construction_controls())
    print("Globally perfect covariance words, entries and concentration exponents", sharpness_controls())
    print("Gadget identities, separated scopes, mixed words, Fourier checks and exact densities", hardness_controls())
