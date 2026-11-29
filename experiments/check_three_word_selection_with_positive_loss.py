"""The exact binary hyperplane envelope and menu fixtures whose optimum is strictly positive."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import acos, asin, pi, sqrt
from random import Random

from certified_moment_bounds_for_edited_ordinary_clauses import optimize_moments
from check_strict_witness_from_three_component_words import measured_menus, physical_controls, torus
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from strict_witness_from_three_component_words import (
    ExteriorComponents, ThreeMenus, loss, moment_objective, row_clauses, select_three, tri_bad_interval,
)


def angular_controls():
    low, high = tri_bad_interval(12)
    w = F(16, 55)
    pi_lower = F(314159, 100000)
    atan_upper = sum((-1)**j*w**(2*j+1)/(2*j+1) for j in range(5))
    assert (2*atan_upper-w)/pi_lower < low
    assert (1+w*w)/(pi_lower*w) < F(19, 16)
    assert 3**2 < 2*(pi_lower*F(19, 16))**2
    checked = 0
    for denominator in (8, 16, 32, 64):
        for bad in range(denominator+1):
            delta = bad/denominator
            equal = 1-3*acos((4*delta-1)/3)/(2*pi)
            degenerate = 2*asin(sqrt(delta))/pi
            envelope = max(equal, degenerate) if 4*bad <= denominator else degenerate
            assert envelope <= float(high)+19*delta/16+1.e-12
            for first in range(denominator-bad+1):
                for second in range(denominator-bad-first+1):
                    third = denominator-bad-first-second
                    coordinates = [(bad+j)/denominator for j in (first, second, third)]
                    observed = 1-sum(acos(2*x-1) for x in coordinates)/(2*pi)
                    assert observed <= envelope+1.e-12
                    checked += 1
            if (denominator-bad) % 3 == 0:
                # Both extremal triangles arise from locally realized constraints.
                symmetric = (bad+(denominator-bad)//3)/denominator
                observed = 1-3*acos(2*symmetric-1)/(2*pi)
                assert abs(equal-observed) < 1.e-12
    print(f"{checked:,} local mass quadruples; rational tangent slope < {(1+w*w)/w/float(pi_lower):.9f}")


def weighted_controls():
    kappa = tri_bad_interval(12)[1]
    f = (kappa + F(1, 4))/3
    near = F(19, 16)
    weight = {1: near, 2: near, 3: F(7, 8)}
    intercept = {1: kappa, 2: kappa, 3: F(1, 8)}
    checked = 0
    for mask, chosen, pivot in product(range(8), range(3), (0, 1)):
        bad = {i for i in range(3) if mask >> i & 1}
        total = 0
        for d in range(3):
            rows = row_clauses(1, 2, 3, bad, d)
            objective = moment_objective(rows, [1, 2, 3], near)
            u = int(chosen != d)
            for v in (0, 1) if not u else ([i for i in range(3) if i != d].index(chosen),):
                word = {1: pivot, 2: u, 3: v}
                packed = pivot+2*u+4*v
                actual = sum(weight[len(row)]*loss((row,), word) for row in rows)
                constant = sum(weight[len(row)]/2**len(row) for row in rows)
                assert actual == constant-sum(c*(-1)**((mask & packed).bit_count()) for mask, c in objective.items())
                price = sum(intercept[len(row)] for row in rows)+actual
                total += price/F(3 if u else 6)
                checked += 1
        missed = not pivot and chosen in bad
        assert total <= len(bad)*f+F(33, 32)*missed
    rows = ((1,), (-1, 2), (1, -2, 3), (-1, -2, -3))
    objective = moment_objective(rows, [1, 2, 3], near)
    upper = sum(weight[len(row)]/2**len(row) for row in rows)/len(rows)
    exact = max(sum(c*(-1)**((m & x).bit_count()) for m, c in objective.items())/len(rows)
                for x in range(8))
    assert upper == exact
    hi, lo, mu, rounds = optimize_moments([1, 2, 3], objective, len(rows), 3,
                                          F(1, 4), known_upper=upper)
    predicted = sum(c*mu[m] for m, c in objective.items())/len(rows)
    assert hi-lo <= F(1, 4) and predicted == lo <= exact <= hi and rounds > 1
    for x in range(8):
        assert sum(mu[m]*(-1)**((m & x).bit_count()) for m in mu) >= 0
    gap = F(3, 32)-f*(F(3, 4)+F(54, 2**25))-F(33, 32*111)
    assert F(24, 10**6) < gap < F(25, 10**6)
    print(f"{checked} weighted codeword prices, {rounds} moment updates; one-in-111 margin {float(gap):.12g}")


def corrupted_menus(side):
    rows = torus(side)
    model = ExteriorComponents(rows)
    menus = measured_menus(model)
    exterior = {v: int(v % 2 == 0) for sites in model.sites.values() for v in sites}
    expected = 0
    forced_pivots = Counter()
    for x, y in product(range(side), repeat=2):
        cell = x*side+y
        if (x+y) % 2:
            fixed = {1: 0, 2: 0, 16: 0, 20: 0}
            expected += 20
        else:
            fixed = {1: 0, 16: 0, 17: 1}
            expected += 16
        fixed_names = {}
        for j, bit in fixed.items():
            a = 60*cell+2*j-1
            menus[-a] = ((bit, bit),)
            fixed_names.update({a: bit, a+1: bit})
        for i in range(32):
            p = 60*side**2+68*cell+i+1
            a = sum((i & j).bit_count() % 2 == bit for j, bit in fixed.items() if j <= 15)
            b = sum((i & j).bit_count() % 2 == bit for j, bit in fixed.items() if j > 15)
            forced_pivots[p] = min(a, b)
        exterior.update(fixed_names)
    assert sum(forced_pivots.values()) == expected == loss(rows, optimal_word(rows, exterior))
    instance = ThreeMenus(model, menus)
    cost, word = select_three(instance, near=True)
    assert expected <= cost == loss(rows, word) < F(3*len(rows), 32)
    assert instance.total_critical == 48*30*side**2
    assert F(1, 1200) < F(expected, len(rows)) <= F(1, 111)
    return rows, menus, expected, cost


if __name__ == "__main__":
    angular_controls()
    weighted_controls()
    for side in (1, 2, 4, 8):
        rows, menus, minimum, returned = corrupted_menus(side)
        print(f"side {side}: exact list optimum {minimum}, returned loss {returned}, {len(rows):,} ordinary rows")
        if side == 2:
            physical_controls(rows, menus, Random(111))
