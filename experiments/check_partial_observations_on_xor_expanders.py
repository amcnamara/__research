"""Verify partial XOR observations, retained detours, joint free packets and literal microscopic draws."""

from copy import copy
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_consistent_xor_expander_cut import partition_support, scaled_true_tables
from check_physical_gate_graph import body_fixture, holds
from check_physical_xor_parent_law import native_coefficient
from check_xor_output_pin_resets import contiguous_fixture, trace_and_color_probability
from interior_selector_marginal import W
from known_parent_xor_gas import BITS, DispersedRing
from partial_observations_on_xor_expanders import PartialCutStage, from_partial_cut_clauses, square_erasures, verify_detours
from passive_packet_perfect_sample import weighted_index
from physical_xor_parent_law import ParentStage
from sampler_cut_mixtures import mgg_edges
from xor_output_pin_resets import PinnedOutputStage


def packing_checks():
    rng = Random(535)
    masks = cuts = routes = 0
    for side in (2,3,4,6,7,8,11,13,19):
        occurrences = mgg_edges(side)
        for _ in range(2):
            rng.shuffle(occurrences)
            edges = dict(enumerate(occurrences))
            detours = square_erasures(edges)
            retained = edges.keys()-detours.keys()
            verify_detours(edges,retained,detours)
            assert all(len(path)==3 for path in detours.values())
            if side>=6:
                assert 16*len(detours) >= side*(side-3) and 32*len(detours)>=side**2
            routes += len(detours)
            masks += 1
            n = side**2
            variants = range(1<<n) if n<=16 else [rng.getrandbits(n) for _ in range(32)]
            for mask in variants:
                boundary = {i for i,(u,v) in edges.items() if ((mask>>u)^(mask>>v))&1}
                assert len(boundary)<=2*len(boundary & retained)
                cuts += 1
            values = [rng.randrange(-11,12) for _ in range(n)]
            energy = {i:(values[u]-values[v])**2 for i,(u,v) in edges.items()}
            assert sum(energy.values()) <= 4*sum(energy[i] for i in retained)
    assert 720**2 < 2**19
    assert 256*F(1,1<<96) + F(256,100*W) + F(1,720) < F(1,256)
    assert F(9,512)+F(41,1<<96)+(338+F(2,96))*F(7,4800*W) < F(1,32)
    return masks,routes,cuts


def printed():
    rng = Random(1913)
    rows_checked = mixed = partial = 0
    for side in (2,3,6):
        n = side**2
        edges = mgg_edges(side)
        offsets = [rng.randrange(2) for _ in edges]
        tables = [tuple(z^x for x in (0,1,1,0)) for z in offsets]
        rows, outputs, ids = body_fixture(n,edges,tables,1,1,7211+side)
        top = {o:pair for o,(pair,_) in outputs.items()}
        routes = square_erasures(top)
        assert routes
        h = {v:rng.randrange(2) for v in ids}
        obs = {o:table[2*h[u]+h[v]] for o,((u,v),table) in outputs.items() if o not in routes}
        plain = from_partial_cut_clauses(rows,3,len(rows)//2,obs,demand_step=1)
        documented = from_partial_cut_clauses(rows,3,len(rows)//2,obs,demand_step=1,detours=routes)
        stage,ring = plain.stage,plain.stage.base
        lam, odds = ring.penalty,stage.odds
        ratio = ((1+lam)/2)**ring.n*lam**sum(obs.values())*((1+lam)/(1+odds))**len(routes)
        assert stage.prefactors==documented.stage.prefactors
        assert stage.prefactors[1]==stage.prefactors[2] and F(stage.prefactors[0],stage.prefactors[1])==ratio
        assert tuple(h[v] for v in plain.parent_ids) in stage.anchors[1:]
        for g,names in enumerate(plain.work_ids):
            if ring.groups[g].kind=="copy":
                assert len(ring.groups[g].words)==(16 if names[0] in obs else 32)
                partial += 1
        tau = tuple(rng.randrange(2) for _ in range(ring.n))
        hs = tuple(h[v] for v in plain.parent_ids)
        words = tuple(rng.choice(group.words) for group in ring.groups)
        bits,_ = plain.named_draw(hs,(tau,words,()))
        assert all(bits[o]==x for o,x in obs.items())
        terms = [stage.parent_group(g,hs).controls(tau,w) for g,w in enumerate(words)]
        for row,(g,j) in zip(rows,ring.letters):
            assert holds(row,bits)==terms[g][j]
            rows_checked += 1
        for i in range(3):
            for _ in range(10):
                support = {rng.randrange(ring.n),ring.n+rng.randrange(len(rows)),
                           stage.first_parent+rng.randrange(n)}
                assert stage.activity(i,support)==documented.stage.activity(i,support)
                assert stage.activity(i,support)==prod(stage.activity(i,c) for c in partition_support(stage,support))
                mixed += 1
        if side==2:
            # Three edges of a spanning tree have gap > 1/5 here. Five erasures cannot all have disjoint detours.
            remaining = set(ids[:1])
            tree = {}
            while len(remaining)<n:
                o = next(o for o,(u,v) in top.items() if (u in remaining)!=(v in remaining))
                u,v = top[o]
                tree[o] = outputs[o][1][2*h[u]+h[v]]
                remaining.update((u,v))
            assert len(tree)<len(top)-len(tree)
            assert from_partial_cut_clauses(rows,3,0,tree).stage.anchors[1:]==stage.anchors[1:]
            first = next(iter(routes))
            broken = {**routes,first:(first,)}
            for pins,provided in (({},None),(obs,broken)):
                try:
                    from_partial_cut_clauses(rows,3,0,pins,detours=provided)
                except ValueError:
                    pass
                else:
                    raise AssertionError("an insufficient retained graph or invalid certificate was accepted")
    return partial,rows_checked,mixed


def four_cycle_weights():
    words = list(product(BITS,repeat=4))
    cases=0
    for lam in (F(1,4),F(1,17),F(1,1<<96)):
        t=2*lam/(1+lam**2)
        p=t/(1+t)
        for obs in product(BITS,repeat=3):
            target=obs[0]^obs[1]^obs[2]
            weights=[F(0),F(0)]
            for h in words:
                w=t**sum(h[i]^h[i+1]^obs[i] for i in range(3))
                for out in BITS:
                    weights[out]+=w*t**(h[0]^h[3]^out)
            assert weights[1-target]/sum(weights)==(1-(1-2*p)**4)/2
            assert weights[1-target]/sum(weights)>p
            cases+=1
    # A supplied retained path may exceed three edges, while still charging each cut only once.
    edges={i:(i,(i+1)%7) for i in range(7)}
    verify_detours(edges,set(range(6)),{6:tuple(range(6))})
    return cases


def marked_words():
    source=contiguous_fixture(2)
    stage=PartialCutStage(source,{2:1})
    ring=stage.base
    tested=0
    for b in BITS:
        for opened in ((),(0,),(3,),(len(ring.letters)-1,),(0,1)):
            for h in product(BITS,repeat=2):
                fixed=copy(stage)
                fixed.pins,fixed.free=dict(enumerate(h)),frozenset()
                actual=native_coefficient(fixed,(b,),set(opened))
                ans=F(0)
                for i,anchor in enumerate(stage.anchors):
                    if int(i!=0)!=b:
                        continue
                    support={stage.first_parent+v for v in (0,1) if h[v]!=anchor[v]}
                    support|={ring.n+j for j in opened}
                    if stage.canonical_parents(i,support)==h:
                        ans+=stage.prefactors[i]*prod(stage.activity(i,c) for c in partition_support(stage,support))
                assert actual==ans*stage.scale*(3*W)**len(ring.letters)
                tested+=1
    return tested


def normalized_draws():
    rng=Random(9283)
    prototype=contiguous_fixture(2)
    ring=prototype.base
    seen=set()
    original=cold=0
    for scale in (1,1<<100):
        with scaled_true_tables(scale):
            local=DispersedRing(ring.n,ring.groups,ring.letters,ring.demand_after,ring.spacer,ring.penalty/scale,ring.demand_step)
            source=ParentStage(local,prototype.reads,prototype.count)
            stage=PartialCutStage(source,{2:1})
            if scale==1:
                mass=stage.count_interval(F(1,3))[0]
                partition=[PinnedOutputStage(source,{2:1,3:x}).exact_count() for x in BITS]
                assert mass==sum(partition)
                ceiling=F(342,341)**9
                assert max(partition)/F(mass)<=ceiling/(1+ceiling)
                hs=tuple(product(BITS,repeat=2))
                weights=[stage.fixed_parents(h).exact_count() for h in hs]
                assert sum(weights)==mass
                def full(gen):
                    h=hs[weighted_index(weights,gen)]
                    return h,stage.fixed_parents(h).prepare_sampler()(gen)
            else:
                mass=stage.exact_count()
                full=stage.prepare_full_sampler()
            for _ in range(8):
                h,completion=full(rng)
                fixed=stage.fixed_parents(h)
                tau,work,_=completion
                assert work[2][0]==1
                trace,p=trace_and_color_probability(fixed,completion)
                controls=[g.controls(tau,w) for g,w in zip(fixed.groups,work)]
                exponent=sum(fixed.groups[g].kind!="probe" and controls[g][j] for g,j in fixed.letters)
                assert F(stage.atom_weight(h,completion),mass)==F(trace*scale**exponent,mass)*p
                if scale==1:
                    original+=1
                    seen.add(work[3][0])
                else:
                    cold+=1
    assert seen=={0,1}
    return original,cold


if __name__=="__main__":
    print("%d shuffled masks, %d certified erased edges and %d cut comparisons." % packing_checks(),flush=True)
    print("%d packet restrictions, %d literal rows and %d mixed-support tests." % printed(),flush=True)
    print("%d exact free-output parity checks on four-cycle detours." % four_cycle_weights(),flush=True)
    print("%d microscopic mixed free/observed coefficients." % marked_words(),flush=True)
    print("%d original and %d strengthened-table complete draws." % normalized_draws())
