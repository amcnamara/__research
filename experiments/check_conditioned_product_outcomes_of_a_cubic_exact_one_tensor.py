"""Audit complex slice determinants, support rigidity, concentrated filters and a decoded raw word."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

import numpy as np
from sympy.polys.domains import ZZ_I

from check_four_terminals_for_pinned_plane_matchings import exact_solutions, prism_source
from check_parity_weight_of_the_planar_cubic_sat_tensor_bank import local_tensor, transform
from conditioned_product_outcomes_of_a_cubic_exact_one_tensor import (
    exact_one_output, prism_probabilities, sharp_filter, shear_at_cap, shear_loss, universal_product_cap)
from correctable_bell_outcomes_on_cubic_sat_links import CubicBellLinks
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from regular_completions_on_half_clique_permissions import half_set_from_color


def determinant(a):
    return a[0][0]*a[1][1]-a[0][1]*a[1][0]


def abs_sq(z):
    return int(z.x*z.x+z.y*z.y)


def gaussian_filters():
    rng = Random(4482)
    counts = Counter()
    for _ in range(500):
        matrices = []
        while len(matrices) < 3:
            a = tuple(tuple(ZZ_I(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(2)) for _ in range(2))
            if determinant(a):
                matrices.append(a)
        k = 1
        for a in matrices:
            norm = sum(abs_sq(z) for row in a for z in row)
            det2 = abs_sq(determinant(a))
            while (k*k+1)**2*det2 < k*k*norm**2:
                k += 1
        coeffs = exact_one_output(matrices)
        total = sum(map(abs_sq,coeffs))
        for key in range(8):
            swapped = [a[::-1] if key>>j & 1 else a for j,a in enumerate(matrices)]
            for i,j,kth in ((0,1,2),(0,2,1),(1,2,0)):
                minor = coeffs[key]*coeffs[key^(1<<i)^(1<<j)]-coeffs[key^(1<<i)]*coeffs[key^(1<<j)]
                exact = -determinant(swapped[i])*determinant(swapped[j])*swapped[kth][0][0]**2
                assert minor == exact
                counts["Gaussian integer slice determinants"] += 1
            assert Fraction(abs_sq(coeffs[key]),total) <= universal_product_cap(k)
            counts["all complex product atoms"] += 1
    return dict(counts)


def exact_support():
    matrices = [((a,b),(c,d)) for a,b,c,d in product((-1,0,1),repeat=4) if a*d != b*c]
    counts = Counter()
    for triple in product(matrices,repeat=3):
        eq = [prod(a[(w>>j)&1][0] for j,a in enumerate(triple))+
              prod(a[(w>>j)&1][1] for j,a in enumerate(triple)) for w in range(8)]
        diagonal = all(a[0][1] == a[1][0] == 0 for a in triple)
        anti = all(a[0][0] == a[1][1] == 0 for a in triple)
        assert (not any(eq[1:7])) == (diagonal or anti)
        counts["complete equality support tests"] += 1
        if diagonal or anti:
            dual = [((a[1][1],-a[1][0]),(-a[0][1],a[0][0])) for a in triple]
            w = exact_one_output(dual)
            assert (set(i for i,c in enumerate(w) if c) == {1,2,4}) == diagonal
            counts["matched singleton supports"] += 1
    return dict(counts)


def constructions():
    counts = Counter()
    for p in range(1,18):
        for q in range(1,26):
            b = Fraction(p,q)
            for i in range(3):
                A = sharp_filter(b,i)
                w = exact_one_output(A)
                target = 1<<i
                mass = sum(c*c for c in w)
                assert Fraction(mass,w[target]**2)-1 == shear_loss(b)
                assert all(w[target^(1<<j)] == 0 for j in range(3))
                assert all(w[target^(1<<j)^(1<<k)]/w[target] == -4*b*b/9
                           for j,k in ((0,1),(0,2),(1,2)))
                counts["exact shear amplitudes"] += 8
    for k in (2,3,5,10,40,100,1000,10000):
        b = shear_at_cap(k)
        A = np.array(sharp_filter(Fraction(b))[0],dtype=float)
        assert abs(np.linalg.cond(A)/k-1) < 1e-10
        leading = float(shear_loss(Fraction(b)))*k**4
        assert 16/27 <= leading <= 16/27+2/k**2
        counts["sharp scaled odds"] += 1
    # An unfiltered symmetric closest product gives the known squared overlap 4/9.
    direction = np.array([[np.sqrt(2/3),1/np.sqrt(3)],[-1/np.sqrt(3),np.sqrt(2/3)]])
    w = transform(local_tensor("W"),[direction]*3)
    assert abs(abs(w[0,0,0])**2/np.vdot(w,w).real-4/9) < 1e-14
    return dict(counts)


def rotated_native():
    rng = np.random.default_rng(775)
    rows = prism_source(6)
    source = CubicBellLinks(rows)
    graph = CubicOccurrenceCompletion(rows)
    sols = exact_solutions(rows,3)
    target = sols[0]
    b = Fraction(1,3)
    trits,charts = [],[]
    variables = [[] for _ in rows]
    for j,r in enumerate(rows):
        index = next(i for i,v in enumerate(r) if v in target)
        matrices = sharp_filter(b,index)
        w = exact_one_output(matrices)
        for i,v in enumerate(r):
            dual = np.linalg.inv(np.array(matrices[i],dtype=float)).T
            variables[v].append((3*j+i,dual))
        total = sum(c*c for c in w)
        law = [c*c/total for c in w]
        trits.append([law[1<<next(i for i,v in enumerate(r) if v in sol)] for sol in sols])
        charts.append(law)
    exact = prism_probabilities(trits)
    assert exact >= (1+shear_loss(b))**-len(rows)
    variable_laws = []
    for ports in variables:
        state = transform(local_tensor("E"),[matrix for _,matrix in ports])
        mass = np.array([abs(state[tuple((mask>>i)&1 for i in range(3))])**2 for mask in range(8)])
        variable_laws.append(mass/mass.sum())
    for attempt in range(100):
        raw = sum(int(rng.choice(8,p=np.array(pr,dtype=float)))<<(3*j) for j,pr in enumerate(charts))
        tag = 0
        for ports,law in zip(variables,variable_laws,strict=True):
            mask = int(rng.choice(8,p=law))
            tag |= sum(((mask>>i)&1)<<site for i,(site,_) in enumerate(ports))
        syndrome = tag^raw
        if source.singleton(tag^syndrome) and source.unrepeat(tag^syndrome) is not None:
            break
    else:
        raise AssertionError("fixture exhausted its sampling budget")
    final = source.unrepeat(raw)
    chosen = {i for i in range(len(rows)) if final>>i & 1}
    w = graph.lift(chosen,Random(378))
    assert graph.decode(w) == chosen
    f,half = half_set_from_color(graph.graph,w)
    native,rows_checked,loss = packed_native_word(len(graph.graph),half,f)
    assert graph.pins <= f and native.sites > 0 and loss == 0
    return dict(complete_verified_native_words=1,perfect_numbered_rows=rows_checked,
                rotated_raw_probability=float(exact))


if __name__ == "__main__":
    for test in (gaussian_filters,exact_support,constructions,rotated_native):
        print(test.__name__,test(),flush=True)
