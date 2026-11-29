"""Compare direct phase, forest, SAT and annular decisions, then score both junction prints."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx
import z3

from check_exact_one_on_triangular_refinements import renamed
from check_sat_loss_at_five_row_junctions import print_native
from correctable_bell_outcomes_on_cubic_sat_links import CubicBellLinks
from curvature_forests_for_refined_exact_one_loss import PlanePhase, minimum_neutral_forest, neutral_forest, two_layer_word
from exact_one_on_triangular_refinements import Refinement, bipyramid, cone
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def brute_forest(edges,charge):
    for n in range(len(charge)):
        for subset in combinations(edges,n):
            uf = nx.utils.UnionFind(range(len(charge)))
            for a,b in subset:
                uf.union(a,b)
            sums = Counter()
            for i,q in enumerate(charge):
                sums[uf[i]] += q
            if all(q%3==0 for q in sums.values()):
                return n
    raise AssertionError("missing spanning tree")


def forest_controls():
    rng = Random(70319)
    counts = Counter()
    for n in range(2,9):
        for _ in range(24):
            all_edges = list(combinations(range(n),2))
            edges = {(rng.randrange(j),j) for j in range(1,n)}
            edges.update(rng.sample(all_edges,min(n//2,len(all_edges))))
            edges = sorted(edges)
            q = [rng.randrange(3) for j in range(n-1)]
            q += [(-sum(q))%3]
            exact = len(minimum_neutral_forest(edges,q))
            assert exact == brute_forest(edges,q)
            approx,lb = neutral_forest(edges,q)
            assert lb <= exact <= len(approx) <= 2*lb
            counts["independent forest minima"] += 1
            counts["distinct tested edge subsets available"] += 1<<len(edges)
    return counts


def optimum_rows(rows):
    xs = [z3.Bool(f'sat_{i}') for i in range(len(rows))]
    conditions = [z3.PbEq([(xs[v],1) for v in row],1) for row in rows]
    solver = z3.Solver()
    lo,hi = -1,len(rows)
    while hi-lo>1:
        mid = (lo+hi)//2
        solver.push()
        solver.add(z3.PbLe([(z3.Not(c),1) for c in conditions],mid))
        decision = solver.check()
        assert decision in (z3.unsat,z3.sat)
        if decision == z3.sat:
            hi = mid
        else:
            lo = mid
        solver.pop()
    return hi


def optimum_phase(model):
    x = [[z3.Bool(f'phase_{j}_{v}') for v in range(3)] for j in range(2*model.m)]
    solver = z3.Solver()
    solver.add([z3.PbEq([(b,1) for b in row],1) for row in x])
    cost = [z3.Or([z3.And(x[w][i],z3.Not(x[b][(i+t)%3])) for i in range(3)])
            for w,b,t in model.links]
    lo,hi = -1,len(cost)
    while hi-lo>1:
        mid = (lo+hi)//2
        solver.push()
        solver.add(z3.PbLe([(c,1) for c in cost],mid))
        decision = solver.check()
        assert decision in (z3.unsat,z3.sat)
        if decision==z3.sat:
            hi=mid
        else:
            lo=mid
        solver.pop()
    return hi


def numbered_loss(model,bits):
    # All 5 incorrect corners are separate proper ordinary OR rows on the original names.
    clauses = []
    for row in model.rows:
        for bad in product(range(2),repeat=3):
            if sum(bad)!=1:
                clauses.append(tuple((v+1)*(-1 if x else 1) for v,x in zip(row,bad)))
    old = sum(x<<i for i,x in enumerate(bits))
    source = CubicBellLinks(model.rows)
    raw = source.repeated(old)
    assert source.unrepeat(raw)==old
    assert sum(((raw>>(3*j))&7).bit_count()!=1 for j in range(model.m))==model.loss(bits)
    counted = 0
    for decorated,root in product((False,True),range(2)):
        anchor,last,blocks=print_native(clauses,decorated)
        word=lift_word(clauses,old,decorated,root,False)
        assert old==word%(1<<model.m) and (word>>(anchor-1))&1==root and word.bit_length()<=last
        # Byte addressing keeps the literal scan linear in the physical output length.
        packed=word.to_bytes((last+7)//8,'little')
        def truth(lit):
            byte,shift=divmod(abs(lit)-1,8)
            return ((packed[byte]>>shift)&1) ^ (lit<0)
        assert sum(not any(truth(lit) for lit in row) for block in blocks for row in block)==model.loss(bits)
        counted += sum(map(len,blocks))
    return counted


def measured_costs():
    rng = Random(7894)
    counts = Counter()
    finite = []
    for d in (4,6,8,12):
        base_model = PlanePhase(Refinement(*bipyramid(d),1).rows)
        old_cost = len(minimum_neutral_forest(base_model.dual_edges,base_model.charge))
        for k in (1,2,3,4,6):
            mesh = Refinement(*bipyramid(d),k)
            rows,_ = renamed(mesh.rows,rng)
            model = PlanePhase(rows)
            uncovered = model.uncovered()
            assert k==1 or uncovered==0
            output,price,lb = model.approximate()
            if sum(bool(x) for x in model.charge)<=10 and model.m<=300:
                flow = minimum_neutral_forest(model.dual_edges,model.charge)
                exact = len(flow)
                assert exact == model.cost(model.integrate(flow))
                assert k*old_cost <= 2*exact and exact <= k*old_cost
                assert lb<=exact<=price<=2*lb
                counts["refined metric minima"] += 1
                if model.m<=24:
                    assert exact == optimum_phase(model)
                    true = optimum_rows(rows)
                    assert 3*true <= 2*exact and exact<=69*true+2*uncovered
                    finite.append((d,k,true,exact,model.loss(output)))
            exhaust = model.m<=16
            assignments = product(range(2),repeat=model.m) if exhaust else (
                [rng.randrange(2) for _ in rows] for j in range(32))
            for bits in assignments:
                raw = model.loss(bits)
                phases = model.from_bits(bits)
                local = model.cost(phases)
                assert local<=69*raw+2*uncovered
                if exhaust:
                    counts["exhaustive Boolean-to-phase conversions"] += 1
                else:
                    counts["random Boolean-to-phase conversions"] += 1
            if k in (1,2,3,6) and d in (4,6,12):
                counts["numbered native clause evaluations"] += numbered_loss(model,output)
                counts["complete paired-printer and anchor outputs"] += 4
            counts["fitted raw clause checks"] += model.m
    assert any(k==1 and raw==0 and cost>0 for d,k,raw,cost,_ in finite)
    assert any(k>1 and raw>0 for d,k,raw,cost,_ in finite)
    print('exact (equator, frequency, raw minimum, forest minimum, returned loss)',finite,flush=True)
    return counts


def annuli():
    counts = Counter()
    for d in (4,6,8,10,12,14,18):
        mesh = cone(d,17)
        xs = [z3.Bool(f'cone_{i}') for i in range(len(mesh.sites))]
        tests = [z3.PbEq([(xs[v],1) for v in row],1) for row in mesh.rows]
        for lo in range(12):
            bits = two_layer_word(mesh,lo)
            ids = mesh.layer(lo,lo+1)
            assert all(sum(bits[v] for v in mesh.rows[j])==1 for j in ids)
            counts["constructed two-layer row checks"] += len(ids)
            for width in (1,2,3,4):
                solver = z3.Solver()
                ids=mesh.layer(lo,lo+width-1)
                solver.add([tests[j] for j in ids])
                assert solver.check() == (z3.unsat if width>=3 and d%6 else z3.sat)
                counts["independent annular decisions"]+=1
                counts["literal annular rows"]+=len(ids)
        by_layer = [set(mesh.layer(t,t+2)) for t in range(0,15,3)]
        assert sum(map(len,by_layer))==len(set.union(*by_layer))
    return counts


if __name__=='__main__':
    for test in (forest_controls,measured_costs,annuli):
        print(test.__name__,dict(test()),flush=True)
