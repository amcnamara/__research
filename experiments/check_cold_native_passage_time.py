"""Check the cold passage-time constants and two-color comparison on literal rings."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial

from correlated_bond_information import log_bounds
from interior_selector_marginal import A, private
from sampler_cut_mixtures import mgg_edges

THETA = F(A, A+1)**2
CONTRACTION = F(49, 50)


def upper_exp_minus(x):
    return 1/sum(x**j/factorial(j) for j in range(64))


def constants():
    amin = 169000*8
    assert 1-2*(1-THETA) > CONTRACTION
    assert 1-F(17, 15)*((1-upper_exp_minus(F(8)))*THETA)**2 < -F(1, 10)
    assert 4*3063*upper_exp_minus(17*CONTRACTION)/(341*CONTRACTION) < F(1, 450000)
    assert F(amin, 450000) + F(1, 1000) < F(amin, 400000)

    # Both fourth-power upper bounds decrease in a and J.
    jmin = 64
    copies = amin*jmin
    clamp = 9*jmin*(24*F(3420, copies)**4 + 272*copies*24*F(800, copies)**4)
    assert clamp < F(1, 1000)
    assert F(jmin, 5)-6 >= F(jmin, 10)
    assert 21+48*63+18 == 3063
    assert 21+48+18 < 3063

    v = F(101, 100)*(1+F(1, 6400))
    lam = F(1, 2**96)
    # Bound each shell prefactor by exp(7/2), leaving room for floor(n/4).
    assert log_bounds(2*v**3*(1+lam)**4)[1] < F(7, 2)
    assert log_bounds(16*v**3*(1+lam))[1] + log_bounds(2)[1]/4 < F(7, 2)
    assert log_bounds(F(5120, 5118))[0] > F(1, 2560)
    assert amin*(F(1, 10240)-F(1, 12000)-F(1, 100000)) > 5
    assert 17*(2+2*F(201, 100)) < 103 and F(amin, 12000)-104 > 8
    return clamp


def local_geometry():
    sites = 0
    for side in range(2, 39):
        degrees = Counter(v for edge in mgg_edges(side) for v in edge)
        assert len(degrees) == side**2 and min(degrees.values()) >= 4
        assert max(degrees.values()) <= 8
        sites += side**2
    shells = 0
    for n in (8, 9, 12, 13, 16):
        for word in range(1 << n):
            if word.bit_count() == n//4:
                f = sum(all(not (word >> ((i+j) % n) & 1) for j in range(3))
                        for i in range(n))
                assert f >= n-3*(n//4)
                shells += 1
    return sites, shells


def common_quantile(p, q):
    """Use a common quantile for the residual laws after a shared field mark."""
    result = {}
    lo = F(0)
    for i, mass in enumerate(p):
        left = F(0)
        for j, other in enumerate(q):
            overlap = min(lo+mass, left+other)-max(lo, left)
            if overlap > 0:
                result[i, j] = overlap
            left += other
        lo += mass
    return result


def relative_entropy(terms):
    lo = hi = F(0)
    for p, q in terms:
        if p:
            a, b = log_bounds(p/q)
            lo += p*a
            hi += p*b
    return lo, hi


def miniature(shift):
    words = tuple(product(range(2), range(3), range(3)))
    mass = {(x, u, v): private(1-x)[u][v]*(A+(v == (u+shift) % 3)) for x, u, v in words}

    @lru_cache(maxsize=None)
    def conditional(word, site):
        variants = [word[:site]+(j,)+word[site+1:] for j in range((2, 3, 3)[site])]
        normalizer = sum(mass[y] for y in variants)
        return tuple(F(mass[y], normalizer) for y in variants)

    @lru_cache(maxsize=None)
    def color_pairs(first, shadow, site):
        p, q = conditional(first, site), conditional(shadow, site)
        field = (F(1, 5), F(2, 5), F(2, 5)) if site == 1 else (F(1, 3),)*3
        residual = [tuple((value-THETA*base)/(1-THETA) for value, base in zip(law, field))
                    for law in (p, q)]
        assert min((*residual[0], *residual[1])) >= 0
        pairs = Counter({(k, k): THETA*w for k, w in enumerate(field)})
        for outcome, prob in common_quantile(*residual).items():
            pairs[outcome] += (1-THETA)*prob
        for value in range(3):
            assert sum(w for (i, _), w in pairs.items() if i == value) == p[value]
            assert sum(w for (_, j), w in pairs.items() if j == value) == q[value]
        assert sum(w for (i, j), w in pairs.items() if i != j) <= (1-THETA)*(first != shadow)
        return pairs

    z = sum(mass[w] for w in words if w[0] == 0)
    joint_start = {((0, 0, 0), w, ()): F(mass[w], z) for w in words if w[0] == 0}
    records = []
    for use_first in (False, True):
        dist = joint_start
        simple = Counter({(0, 0, 0): F(1)}) if use_first else Counter(
            {w: F(mass[w], z) for w in words if w[0] == 0})
        entropy_budget = F(0)
        for step in range(3):
            moved = defaultdict(F)
            direct = defaultdict(F)
            for word, prior in simple.items():
                for site in range(3):
                    law = (1, 0) if use_first and step == site == 0 else conditional(word, site)
                    for j, prob in enumerate(law):
                        direct[word[:site]+(j,)+word[site+1:]] += prior*prob/3
            for (first, shadow, history), prior in dist.items():
                p = (1, 0) if step == 0 else conditional(first, 0)
                q = conditional(shadow, 0)
                if use_first:
                    entropy_budget += prior*relative_entropy(zip(p, q))[1]/3
                for j, prob in enumerate(p if use_first else q):
                    if prob:
                        moved[(j, *first[1:]), (j, *shadow[1:]), history+(j,)] += prior*prob/3
                for site in (1, 2):
                    for (i, j), prob in color_pairs(first, shadow, site).items():
                        x = first[:site]+(i,)+first[site+1:]
                        y = shadow[:site]+(j,)+shadow[site+1:]
                        moved[x, y, history+(x[0],)] += prior*prob/3
            projection = Counter()
            for (first, shadow, _), w in moved.items():
                projection[first if use_first else shadow] += w
            assert projection == Counter(direct) and sum(moved.values()) == 1
            dist, simple = moved, direct
        hist = Counter()
        for (_, _, history), w in dist.items():
            hist[history] += w
        records.append(hist)
    reference, controlled = records
    assert relative_entropy((w, reference[h]) for h, w in controlled.items())[1] < entropy_budget
    return color_pairs.cache_info().currsize, len(reference)


if __name__ == '__main__':
    clamp = constants()
    vertices, shell_words = local_geometry()
    results = [miniature(shift) for shift in range(3)]
    print(f'{vertices} selector degrees, {shell_words} native boundary words,'
          f' {sum(n for n, _ in results)} coupled update tables,'
          f' {sum(n for _, n in results)} Boolean histories')
    print(f'Clamping entropy below {float(clamp):.8g} per raw site;'
          ' all path, shell and mean-time inequalities passed.')
