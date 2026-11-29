"""Sharp marked tail, complete ideal draw and both literal prints on a regular connected cycle."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_weak_filter_on_the_original_marked_sat_lift import DEGREE, log_interval
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, rename_marks, row_marks
from sampling_independent_measured_parities_on_a_connected_star_cycle import (
    IndependentMarkedGroups, native_repetition_draw,
)


def signed_repeat_cycle(k, repeats, seed):
    if k < 3 or repeats < 2:
        raise ValueError("use at least three bags and two repeats")
    rng = Random(seed)
    sites = lambda i,a: 1+30*(i%k)+(a%30)
    planted = {v:rng.randrange(2) for v in range(1,30*k+1)}
    shifts = [2]*(k-1)+[(1-2*(k-1)) % 30]
    if shifts[-1] in (0,1,29):
        shifts[-2] = 7
        shifts[-1] = (shifts[-1]-5)%30
    assert all(2<=s<=28 for s in shifts) and sum(shifts)%30 == 1
    rows = []
    graph = nx.Graph()
    intended = {}
    for i,shift in enumerate(shifts):
        pairs = [(sites(i,a),sites(i+1,a+shift)) for a in range(30)]
        graph.add_edges_from(pairs)
        for j in range(repeats):
            index = i*repeats+j
            p = 30*k+index+1
            planted[p] = 0
            intended[p] = tuple(tuple(sorted(pair)) for pair in pairs[:2])
            slots = divmod(index%225,15)
            sides = [list(range(0,30,2)),list(range(1,30,2))]
            for bank,slot in zip(sides,slots):
                bank[0],bank[slot] = bank[slot],bank[0]
            # One exceptional negative marked row per 64 pivots, spread over the bags.
            damaged = j < repeats//64 or (j == repeats//64 and
                      (i+1)*(repeats%64)//64 > i*(repeats%64)//64)
            for a in sides[0]+sides[1]:
                u,v = pairs[a]
                sign = a % 2
                left = rng.randrange(2)
                right = sign ^ left ^ int(not (a==1 and damaged))
                clause = [(-p if sign else p), (-u if left^planted[u] else u),
                          (-v if right^planted[v] else v)]
                rng.shuffle(clause)
                rows.append(tuple(clause))
    assert nx.is_connected(graph) and all(deg==2 for _,deg in graph.degree())
    marks = row_marks(rows,compiled=True,designation=set(intended))
    assert marks==intended and literal_score(rows,planted)==0
    return tuple(rows),marks


def exact_words():
    # Compare complete ideal word probabilities for independent, non-coordinate
    # masks. Every one of their affine fibers has the expected size.
    trials = 0
    for n in range(4,9):
        masks = [(1 << i) | (1 << (n-1)) for i in range(n-1)]
        copies = [(2+j%3, (j+1)%2) for j in range(len(masks))]
        t = F(1,7)
        ratio = (1-t)/(1+t)
        marg = [(1/(1+ratio**(2*(r-2*c)))) for r,c in copies]
        scores = []
        law = []
        fibers = {}
        for x in range(1<<n):
            bits = tuple((a&x).bit_count()%2 for a in masks)
            costs = sum(c if not b else r-c for (r,c),b in zip(copies,bits))
            scores.append(ratio**(2*costs))
            law.append(prod(a if not b else 1-a for a,b in zip(marg,bits))/2)
            fibers[bits] = fibers.get(bits,0)+1
        assert set(fibers.values())=={2}
        z = sum(scores)
        assert all(h/z==v for h,v in zip(scores,law))
        trials += 1<<n
    return trials


def laplace_controls():
    checks = 0
    for k in (1,2,3):
        size = 1 << k
        amp = [prod(1 if s&(1<<i) else i+2 for i in range(k)) for s in range(size)]
        weight = sum(v*v for v in amp)
        def mgf(vectors,z):
            total = F(0)
            for y in range(size):
                terms = [sum(vec[j]*(-1)**((s&y).bit_count()%2) for s,vec in enumerate(vectors))
                         for j in (0,1)]
                total += z**y.bit_count()*sum(u*u for u in terms)
            return total/(size*weight)
        for z in (F(0),F(1,3),F(2,3)):
            optimal = prod(F((a+1)**2+z*(a-1)**2, 2*(a*a+1)) for a in range(2,k+2))
            assert mgf([(v,0) for v in amp],z)==optimal
            for signs in range(1 << size):
                vec = [v*(-1 if signs&(1<<s) else 1) for s,v in enumerate(amp)]
                assert mgf([(v,0) for v in vec],z)<=optimal
                # Garbage and a subnorm flag, both controlled by the syndrome.
                lifts = [(F(3*v,5), F(4*v,5)) if s%3 else (0,F(v,2))
                         for s,v in enumerate(vec)]
                assert mgf(lifts,z)<=optimal
                checks += 2
    return checks


def exact_degree_checks():
    R = DEGREE//2
    t = F(1,98304)
    p = t*t/(1+t*t)
    damaged = R//64
    # Prove the reported actual-degree single-cell intervals without rounded exponentials.
    ln_a = log_interval((1-t)/(1+t))
    lo,hi = log_interval(1-2*p)
    assert 2*(R-2*damaged)*ln_a[1] < log_interval(F(1,10**30))[0]
    # e=(1-sqrt(1-(1-2p)^(2R)))/2 increases with the powered term.
    for x, lower in ((F(486,1000),True),(F(487,1000),False)):
        val = log_interval(1-(1-2*x)**2)
        assert (2*R*lo>val[1]) if lower else (2*R*hi<val[0])
    q_low,q_high = F(184,10**6),F(186,10**6)
    assert R*hi < log_interval(1-2*q_low)[0] and R*lo > log_interval(1-2*q_high)[1]
    q_ideal_low = (1-F(1,10**15))**2/(2*(1+F(1,10**30)))
    assert q_ideal_low > F(499,1000)
    assert F(36,10**5) < 2*q_low and q_high/q_ideal_low < F(4,10**4)
    gamma = (F(30967,100000)-F(1,64))/(1-2*F(1,64))
    lower,upper = log_interval(4*gamma*(1-gamma))
    assert F(419,10000)<-upper/4<=-lower/4<F(42,1000)
    return R, damaged, float(-upper/4)


def native_controls():
    k,R = 24,16
    rows,marks = signed_repeat_cycle(k,R,54372)
    checks = MarkedComparisons(rows,marks,set(marks))
    model = IndependentMarkedGroups(checks)
    rng = Random(76284)
    assert len(model.votes)==k and all(sum(c.values())==R for c in model.votes.values())
    assert sum(min(c[0],c[1]) for c in model.votes.values())==k*R//64
    # Force every possible single incorrect class. Its proposed four-site values
    # must survive the received-equation repair and the two-orientation choice.
    results = []
    for a in model.votes:
        values = dict(model.preferred)
        values[a] ^= 1
        candidate = model.protect_received_stars(values)
        assert candidate.unprotected<=R+k*R//64 and 2*candidate.cost<=15*candidate.unprotected
        assert literal_score(rows,candidate.word)==candidate.cost and 32*candidate.cost<3*len(rows)
        results.append(candidate.cost)
    for mode in ("ideal","erased"):
        values = model.draw_values(F(1,4),rng,mode=mode)
        x = model.uniform_exterior(values,rng)
        assert all((a&x).bit_count()%2==b for a,b in values.items())
    native = []
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        printed,names = transformed([c for block in blocks for c in block],rng)
        named = rename_marks(marks,names)
        pair = []
        for mode in ("ideal","erased"):
            # Fixed seed seven exercises an actual wrong-class draw on each physical print.
            source = Random(7) if mode=="erased" else rng
            draw = native_repetition_draw(printed,named,F(1,4),source,mode=mode,condition=True)
            if mode=="erased":
                assert draw.marked_errors in (20,22)
            assert set(draw.word)=={abs(v) for row in printed for v in row}
            assert literal_score(printed,draw.word)==draw.cost and 32*draw.cost<3*len(rows)
            pair.append((draw.marked_errors,draw.cost))
        native.append((len(printed),tuple(pair)))
    return (len(rows),len(marks),min(results),max(results)),native


if __name__=="__main__":
    print("Independent ideal word atoms and signed or heralded Laplace comparisons",
          exact_words(),laplace_controls(),flush=True)
    print("Original degree copies, minority count and critical pR",exact_degree_checks(),flush=True)
    print("Ordinary rows, pivots, single-fault loss range; native clauses, measured errors and losses",
          native_controls())
