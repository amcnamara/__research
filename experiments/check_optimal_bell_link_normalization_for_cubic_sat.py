"""Contract actual complex frames, certify balanced norms, and score small and large parities."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod, sqrt
from random import Random

import numpy as np
import z3

from check_four_terminals_for_pinned_plane_matchings import (
    CUBIC_NO, IndependentColoring, exact_solutions, prism_source)
from check_parity_weight_of_the_planar_cubic_sat_tensor_bank import local_tensor, transform
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from optimal_bell_link_normalization_for_cubic_sat import (
    balanced_instance, capped_prism_mask, dual_norm_power, occurrence_lists, open_norm_sq)
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from regular_completions_on_half_clique_permissions import color_from_half_set, half_set_from_color


def literal_network(rows, active, weights, frames, *, exhaustive=False):
    groups = occurrence_lists(rows)
    index = {(v,j):3*j+i for j,row in enumerate(rows) for i,v in enumerate(row)}
    operands, vars_out, clauses_out = [], [], []
    norm = 1.
    for v, group in enumerate(groups):
        tensor = local_tensor("E")
        tensor[1,1,1] = active[v]
        out = transform(tensor, [frames[e] for e in group])
        vars_out.append((out, [index[e] for e in group]))
    for j, row in enumerate(rows):
        tensor = local_tensor("W")
        for i,v in enumerate(row):
            one = tuple(int(k==i) for k in range(3))
            tensor[one] = weights[v,j]
        out = transform(tensor, [np.linalg.inv(frames[v,j]).T for v in row])
        clauses_out.append((out, [index[v,j] for v in row]))
    for tensor, names in vars_out+clauses_out:
        norm *= float(np.vdot(tensor, tensor).real)
        operands.extend((tensor, names))
    # The default bound is the size of one input, eight. Two adjacent
    # ternary tensors already need sixteen entries after joining one wire.
    raw = np.einsum(*operands, [], optimize=("greedy", 1 << 16))
    if exhaustive:
        # Expand both full banks in the same wire order, then perform a bilinear dot.
        vectors = []
        for pieces in (vars_out, clauses_out):
            array = np.array(1.)
            labels = []
            for tensor, names in pieces:
                array = np.multiply.outer(array, tensor)
                labels.extend(names)
            vectors.append(array.transpose(np.argsort(labels)).reshape(-1))
        assert abs(np.dot(*vectors)-raw) <= 2e-8*(1+abs(raw))
    return raw, norm


def random_frame(rng):
    def unitary():
        matrix = rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
        q, _ = np.linalg.qr(matrix)
        return q
    singular = np.exp(rng.uniform(-.32,.32,2))
    return (unitary()*singular)@unitary()


def norm_certificates():
    counts = Counter()
    rng = Random(418)
    nrng = np.random.default_rng(142)
    for rows in (prism_source(4), prism_source(6), CUBIC_NO, prism_source(12)):
        m = len(rows)
        solutions = exact_solutions(rows, 3)
        for run in range(5):
            if len(solutions) == 3:
                numerators = [1+rng.randrange(8) for _ in solutions]
                p = [sum(Fraction(k,sum(numerators)) for k,sol in zip(numerators,solutions)
                         if v in sol) for v in range(m)]
            else:
                p = [Fraction(1,3)]*m
            choices = {(v,j):Fraction(rng.randrange(3,12),7) for j,row in enumerate(rows) for v in row}
            clause_norms = [Fraction(rng.randrange(5,14),5) for j in rows]
            acts, scales = balanced_instance(rows, p, choices, clause_norms)
            d, lower = dual_norm_power(rows, acts, choices, p)
            balance = open_norm_sq(rows, acts, choices, scales)
            assert lower == balance**d
            # A second fractional feasible word can only lower the entropy certificate.
            d0, trivial = dual_norm_power(rows, acts, choices, [Fraction(1,3)]*m)
            assert trivial <= balance**d0
            for trial in range(12):
                altered = {e:x*Fraction(rng.randrange(1,8),4) for e,x in scales.items()}
                assert open_norm_sq(rows, acts, choices, altered) >= balance
                counts["exact diagonal perturbations"] += 1
            lam = [sqrt(float(a))*1j**rng.randrange(4) for a in acts]
            omega = {e:sqrt(float(a))*1j**rng.randrange(4) for e,a in choices.items()}
            scalar = sum(prod(lam[v] for v in sol)*prod(omega[v,j] for j,row in enumerate(rows)
                         for v in row if v in sol) for sol in solutions)
            for t in range(5):
                matrices = {e:(random_frame(nrng) if t else np.eye(2))@np.diag([1,sqrt(float(h))])
                            for e,h in scales.items()}
                value, norm = literal_network(rows, lam, omega, matrices,
                                             exhaustive=(m<=6 and run==0 and t in (0,1)))
                assert abs(value-scalar) < 1e-7*(1+abs(scalar))
                assert norm >= float(balance)*(1-1e-11)
                if t==0:
                    assert abs(norm/float(balance)-1)<1e-11
                counts["complex network contractions"] += 1
                counts["full wire terms in independent bank dots"] += (2**(3*m) if
                       m<=6 and run==0 and t in (0,1) else 0)
            counts["exact weighted entropy equalities"] += 1
    return counts


def exact_frames():
    # Integer unimodular shears and coordinate swaps keep all scalar norms rational.
    counts = Counter()
    rng = Random(313)
    for rows in (prism_source(6), CUBIC_NO, prism_source(12)):
        m = len(rows)
        for alpha, beta in ((1,1),(256,2)):
            for trial in range(16):
                variable, clause = {}, {}
                for j,row in enumerate(rows):
                    for v in row:
                        a,b = rng.randrange(-2,3), rng.randrange(-2,3)
                        matrix = ((1+a*b,a),(b,1))
                        dual = ((1,-b),(-a,1+a*b))
                        if rng.randrange(2):
                            matrix,dual = matrix[::-1],dual[::-1]
                        variable[v,j],clause[v,j] = matrix,dual
                norm = 1
                for side in ("E","W"):
                    groups = (occurrence_lists(rows) if side=="E" else
                              [[(v,j) for v in row] for j,row in enumerate(rows)])
                    for group in groups:
                        matrices = [(variable if side=="E" else clause)[e] for e in group]
                        total = 0
                        for out in product(range(2), repeat=3):
                            if side=="E":
                                val = prod(u[b][0] for b,u in zip(out,matrices))
                                val += alpha*prod(u[b][1] for b,u in zip(out,matrices))
                            else:
                                val = beta*sum(prod(u[b][int(i==k)] for i,(b,u) in enumerate(zip(out,matrices)))
                                               for k in range(3))
                            total += val*val
                        norm *= total
                        counts["integer transformed tensor entries"] += 8
                assert 4**m*norm**3 >= (729*alpha**2*beta**6)**m
                counts["logical and native optimal-scale inequalities"] += 1
    return counts


def prism_policies():
    counts = Counter()
    for m in (6,12,18):
        rows = prism_source(m)
        solutions = exact_solutions(rows,3)
        words = [sum(1<<v for v in sol) for sol in solutions]
        assert len(words)==3 and sum(words)==2**m-1 and all(len(s)==m//3 for s in solutions)
        for k in (Fraction(1),Fraction(101,100),Fraction(17,16),Fraction(5,4),Fraction(2),Fraction(m)):
            r = k**-6
            if m<18:
                power = [r**i for i in range(m+1)]
                largest = max(sum(power[(w^center).bit_count()] for w in words) for center in range(1<<m))
                assert largest/(1+r)**m == capped_prism_mask(m,k)
                counts["complete heterogeneous box centers"] += 1<<m
            # Independent policy enumeration on three occupancy counts includes all centers.
            n = m//3
            best = max(sum(r**(n+sum(t)-2*t[i]) for i in range(3))
                       for t in product(range(n+1),repeat=3))/(1+r)**m
            assert best == capped_prism_mask(m,k)
            counts["three-class center counts"] += (n+1)**3
        for rr in (Fraction(1,2),Fraction(1,3),Fraction(1,2**m)):
            p = rr**6/(1+rr**6)
            exact = 3*p**(m//3)*(1-p)**(2*m//3)
            assert exact == 3*(rr**2/(1+rr**6))**m
            assert 1-(1-p)**m <= m*rr**6
            norm = ((1+rr**6)*3/rr**2)**m
            bell = Fraction(9,2**(3*m))/norm
            assert bell == exact*Fraction(3,24**m)
            counts["diagonal decision and Bell scales"] += 1
    return counts


def native_and_rounding():
    rows = prism_source(6)
    source = CubicOccurrenceCompletion(rows)
    solutions = exact_solutions(rows,3)
    blocked = set(source.pins)
    for v, js in enumerate(source.by_variable):
        blocked.add(source.links[v,js[0]][0])
    failed = IndependentColoring(source.graph, blocked)
    assert failed.solver.check()==z3.unsat
    selected = IndependentColoring(source.graph, source.pins)
    assert selected.solver.check()==z3.sat
    colors = dict(zip(selected.edges,selected.colors(),strict=True))
    assert source.decode(colors) in solutions
    factor, half = half_set_from_color(source.graph,colors)
    assert color_from_half_set(source.graph,factor,half)==colors and source.pins<=factor
    word, rows_checked, loss = packed_native_word(len(source.graph),half,factor)
    assert loss==0 and word.sites>0
    # All weights stay nonzero but the signed sum can cancel on this positive support.
    active = [1]*len(rows)
    active[min(solutions[-1])] = -2
    weights = {(v,j):1 for j,row in enumerate(rows) for v in row}
    value,_ = literal_network(rows,active,weights,{e:np.eye(2) for e in weights},exhaustive=True)
    assert value==0 and len(solutions)==3
    return {"physical SAT and truncated UNSAT decisions":2, "perfect native rows":rows_checked,
            "signed cancellation terms":2**(3*len(rows))}


if __name__ == "__main__":
    for test in (norm_certificates,exact_frames,prism_policies,native_and_rounding):
        print(test.__name__, dict(test()), flush=True)
