"""Exact cyclic residual, discrete Fourier menu, old clause and unpinned physical controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
from random import Random

from beating_random_on_latin_clauses import Group, SIGNS, raw, terms
from cubic_residues_on_cyclic_clause_tables import deterministic_no, dyadic_residue_bounds, explicit_prime, matched_plant
from native_reprint_of_robust_matching_losses import excess, raw_parity_rows
from phase_components_for_cyclic_clause_loss import (
    adjacent_phases, best_last, estimate_numbered_table, phase_values,
    pointed_sources, preferred, residual_squared, row_class_model, sampled_model, solve, trig_thresholds,
)
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift


def translated_squares():
    count = 0
    for d in (2, 3):
        words = list(product(SIGNS, repeat=d))
        for table in product(SIGNS, repeat=d*d):
            bound = residual_squared(table, ())
            for a in words:
                for b in words:
                    diag = [sum(table[i*d+(k-i)%d]*a[i]*b[(k-i)%d] for i in range(d)) for k in range(d)]
                    translated = sum(table[i*d+j]*table[((i+h)%d)*d+(j-h)%d]*a[i]*a[(i+h)%d]*b[j]*b[(j-h)%d]
                                     for h, i, j in product(range(d), repeat=3))
                    assert translated == sum(x*x for x in diag)
                    assert sum(map(abs, diag))**2 <= min(d*translated, bound*d**4)
                    count += 1
    return count


def gaussian_integer_fourier():
    # At order four each Fourier vector is Gaussian integral before normalization.
    roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
    masks = trig_thresholds(4)
    checks = 0
    for b, c in product(tuple(product(SIGNS, repeat=4)), repeat=2):
        total_modulus_bound = 0
        recovered = [0]*4
        for f in range(4):
            def coeff(word):
                return tuple(sum(x*roots[-f*j % 4][part] for j, x in enumerate(word)) for part in (0, 1))
            u, v = coeff(b)
            x, y = coeff(c)
            re, im = u*x+v*y, u*y-v*x
            total_modulus_bound += abs(re)+abs(im)
            for part, n in ((0, re), (1, -im)):
                vals = [roots[f*j % 4][part] for j in range(4)]
                weak = tuple(1 if t >= 0 else -1 for t in vals)
                strict = tuple(1 if t > 0 else -1 for t in vals)
                assert weak in masks and strict in masks
                for j in range(4):
                    recovered[j] += n*(weak[j]+strict[j])//2
        assert total_modulus_bound <= 32
        assert recovered == [4*sum(b[j]*c[(i+j)%4] for j in range(4)) for i in range(4)]
        checks += 1
    return checks


def true_opt(corners):
    d = isqrt(len(corners))
    _, _, cells = terms(Group((d,)), corners)
    words = tuple(product(SIGNS, repeat=d))
    return min(best_last(cells, a, b) for a, b in product(words, repeat=2))


def phase_controls():
    rng = Random(713)
    recovered = tested = 0
    for d in (5, 6, 11, 16, 97, 128):
        phase = tuple(tuple(rng.choice(SIGNS) for _ in range(d)) for _ in range(3))
        clean = phase_values(phase)
        noisy = tuple(x*(-1 if d >= 97 and rng.randrange(24) == 0 else 1) for x in clean)
        menu = adjacent_phases(noisy)
        assert clean in [phase_values(p) for p in menu]
        recovered += 1
    for d in (3, 4, 5):
        for _ in range(4):
            phase = tuple(tuple(rng.choice(SIGNS) for _ in range(d)) for _ in range(3))
            signs = phase_values(phase)
            corners = tuple(rng.choice([f for f in product(SIGNS, repeat=3) if -prod(f) == s]) for s in signs)
            assert residual_squared(signs, ((F(1), phase),)) == 0
            _, _, cells = terms(Group((d,)), corners)
            target = true_opt(corners)[0]
            for t in (1, 2):
                best, word = sampled_model(corners, ((F(1), phase),), t, use_exact=False)
                assert best == raw(cells, word) and F((best-target)**2, d**4)*16*t <= 49
                tested += 1
            lo, hi, witness = solve(corners)
            assert lo <= target <= hi == raw(cells, witness) and hi-lo <= F(d*d, 1<<18)
    return recovered, tested


def periodic_obstruction():
    checked = 0
    for d in (5, 10, 15):
        s = tuple(1-2*int(i%5 == j%5 == 0) for i, j in product(range(d), repeat=2))
        shifts = [(a+2*c,b-2*c) for a, b, c in product((0,1), repeat=3)]
        defects = sum(prod(s[((i+u)%d)*d+(j+v)%d] for u,v in shifts) == -1
                      for i,j in product(range(d), repeat=2))
        assert 25*defects == 8*d*d
        for p in adjacent_phases(s):
            values = phase_values(p)
            assert all(prod(values[((i+u)%d)*d+(j+v)%d] for u,v in shifts) == 1
                       for i,j in product(range(d), repeat=2))
            coefficient = F(sum(a*b for a,b in zip(s, values)), d*d)
            assert abs(coefficient) <= F(23, 25)
            for scalar in (coefficient, F(-1), F(1), F(5,4)):
                assert residual_squared(s, ((scalar, p),)) >= F(1, 25**2)
        model = row_class_model(s)
        assert len(model) == 4 and residual_squared(s, model) == 0
        checked += d*d
    d = 11
    diagonal = tuple(1-2*int(i == j) for i,j in product(range(d), repeat=2))
    shifts = [(a+2*c,2*b-2*c) for a,b,c in product((0,1),repeat=3)]
    broken = sum(prod(diagonal[((i+u)%d)*d+(j+v)%d] for u,v in shifts) == -1
                 for i,j in product(range(d),repeat=2))
    assert broken == 8*d and row_class_model(diagonal) is None
    assert residual_squared(diagonal, row_class_model(diagonal, limit=d)) == 0
    return checked+d*d


def polynomial_phases():
    quadratic = mixed = 0
    for p in (5, 7, 11, 13, 17):
        for a, h in product(range(1, p), repeat=2):
            for b in range(p):
                differences = {(a*((x+h)**2-x*x)+b*h) % p for x in range(p)}
                assert len(differences) == p
                quadratic += 1
        for h in range(1, p):
            for a, b in product(range(p), repeat=2):
                values = [(a*x**3+b*(x+h)**3) % p for x in range(4)]
                first = [y-x for x, y in zip(values, values[1:])]
                second = [y-x for x, y in zip(first, first[1:])]
                third = (second[1]-second[0]) % p
                assert third == 6*(a+b) % p
                if (a+b) % p == 0:
                    assert second[0] % p == 6*b*h % p
                mixed += 1
    return quadratic, mixed


def noise_orientations():
    # Measure a local planted corner relative to its three planted spins.
    words = list(product(SIGNS, repeat=3))
    law = {w: F() for w in words}
    for w in words:
        flips = w.count(-1)
        if flips == 1:
            law[w] = F(9,16)*F(17,18)/3
        elif flips == 2:
            law[w] = F(7,16)/3
        elif flips == 3:
            law[w] = F(9,16)*F(1,18)
    assert sum(law.values()) == 1 and law[(1,1,1)] == 0
    assert all(sum(mass*w[i] for w, mass in law.items()) == 0 for i in range(3))
    assert sum(-mass*prod(w) for w, mass in law.items()) == F(1,8)
    return len(words)


def corner_controls():
    checked = mass = 0
    for d in (3, 5, 7):
        original = deterministic_no(d)
        plant = (tuple((-1)**i for i in range(d)), tuple((-1)**i for i in range(d)), (1,)*d)
        yes = matched_plant(original, plant)
        assert Counter(original) == Counter(yes) and preferred(original) == preferred(yes)
        assert all(plant[0][i] != f[0] or plant[1][j] != f[1] or plant[2][(i+j)%d] != f[2]
                   for (i,j), f in zip(product(range(d), repeat=2), yes))
        for corners in (original, yes):
            _, _, cells = terms(Group((d,)), corners)
            true, word = true_opt(corners)
            assert true == raw(cells, word)
            checked += d*d
            if d > 5:
                continue
            # Supply the exact row-class decomposition to the general field rule as well.
            model = row_class_model(preferred(corners), limit=d)
            lo, hi, witness = solve(corners, extra_models=(model,))
            assert lo == true == hi == raw(cells, witness)
            rows = [tuple((1+v)*(1 if spin < 0 else -1) for v, spin in zip((i,d+j,2*d+(i+j)%d), f))
                    for (i,j), f in zip(product(range(d), repeat=2), corners)]
            names, recovered = pointed_sources(rows)
            assert recovered == corners
            lift = RobustMatchingLift(rows, 13)
            result = estimate_numbered_table(raw_parity_rows(lift))
            if result is None:
                # The default detector may decline an unpromised small table.
                continue
            mean, radius, old, bits = result
            actual = sum(not any(bits[abs(v)] ^ (v<0) for v in row) for row in old)
            assert actual == true and radius < F(1, 1<<22)
            clone = RobustMatchingLift(old, 13)
            assert excess(lift, clone.encode(bits)) == 2*actual
            mass += 4*len(lift.base)
    assert mass > 0
    p = explicit_prime()
    assert p == 207*(1<<256)+1
    for floor in range(256, 1025):
        single, triple = dyadic_residue_bounds(floor)
        exact_test = 2*F(1, 1<<(floor//2)) + F(16,1<<floor) + F(3*16*(floor+2),1<<(floor//8))
        assert 6*single+triple < F(1,1<<18) and exact_test < F(1,1<<18)
    return checked, mass, p.bit_length()


if __name__ == "__main__":
    print("Exact translated norm identities:", translated_squares())
    print("Exact discrete Fourier convex representations:", gaussian_integer_fourier())
    print("Phase recovery fixtures and empirical response controls:", phase_controls())
    print("Periodic cubic obstruction cells:", periodic_obstruction())
    print("Quadratic translation and joint polynomial degree tests:", polynomial_phases())
    print("Exact planted corner probabilities:", noise_orientations())
    print("Matched corner cells, scored numbered rows and certified prime bits:", corner_controls())
