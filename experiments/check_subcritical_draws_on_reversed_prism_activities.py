"""Reverse one and then every unary on the same physical numbering as the mixed-gate control."""

from fractions import Fraction as F
from itertools import product
from math import comb,prod
from random import Random
import sys

import networkx as nx

from check_mixed_private_gates_on_the_numbered_prism import (
    dual_source, refused, sender_weights, shape, source, verify_incidences,
)
from mixed_private_gates_from_received_prism_observations import PrivateGateShore, ReceivedPrivateGates
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore
from subcritical_draws_on_reversed_prism_activities import (
    BranchKernel, BranchReference, BranchShore, Cost, choose_shore,
    coefficients, simple_vacant_root, tilt,
)
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


def many(n,extra=True):
    """Reuse the three selector slots as unary attachments. The unused old shore is contradictory."""
    if n%2 or n<4:
        raise ValueError("even core required")
    edge_count=2*n*(n-1)
    job,edges=source(n,side=2*((edge_count+5)//6))
    color=nx.bipartite.color(job.prism)
    order=list(job.prism.edges())
    def active(e):
        return len(job.prism)+12*e+5*(1-color[order[e][0]])
    checks=list(job.checks[2:])
    used=3+job.source_edges+2*len(edges)
    # A nonzero triangle parity and a zero one preclude a uniform determinant sign under flips.
    if extra:
        j=len(checks)-3*len(edges)+2
        u,v,s=checks[j]
        checks[j]=u,v,s^1
        i,k,s=edges[0]
        edges[0]=i,k,s^1
    for u in range(n):
        last=3+(u+1)*(n-2)-1
        bias=u if u<3 else used+u-3
        checks.append((active(last)+2,active(bias)+3,1))
    job.probe=active(0)+4,1
    job.checks=tuple(checks)
    assert job.source_edges==n*(n-2)
    assert len({j for a,b,t in checks for j in (a,b)})==2*len(checks)
    assert all(job.probe[0] not in (a,b) for a,b,t in checks)
    # The old layout's reserved three edges are no longer free.
    constant=3**(len(order)-edge_count)*2**(job.source_edges//2)
    return job,edges,constant


def expected_many(n,extra=True):
    return (2**comb(n,2)+
            sum((2*comb(n//2,k)-(comb(n//2-2,k-2) if k>=2 and extra else 0))
                *2**(k+comb(n-k,2)) for k in range(1,n//2+1)))


def physical(decorated):
    from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
    from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
    from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
    from check_registered_cyclic_planar_sat_words import checked_repeated_words
    from check_two_unmeasured_names_in_a_guarded_sat_prism import sector_count,spins
    from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
    from included_rows_at_one_common_sat_temperature import grid_weight
    from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
    from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
    from planar_independent_sets_in_named_buffered_sat_reference_words import (
        independent_set_print, triangle_rich_cubic,
    )
    from prism_shore_product_coins import vacant_product_root
    from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
    from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference
    single,signs=source(tilt=1)
    joint,edges,constant=many(4)
    dual,bins=dual_source()
    rich,_=triangle_rich_cubic(single.prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=15919+decorated)
    digest=stream_digest(case.native.printed)
    assert digest==("2dd1f5238e0a62fd20e40e040af315423b350b58d9546db0b57680c0c027efa5",
                    "f8a48dbe38bdb30d1b251d3ee96499a79bad73914b5e0462361f3d3f51b1b556")[decorated]
    reader=NumberedCyclicSAT(case.native.printed)
    pins=physical_pins(case,case.frame(0,Random(9553)))
    repeats=2*len(rich)+31
    weight=grid_weight(COLD_CELL)**repeats
    print("input",decorated,digest,repeats,flush=True)
    words,expected=[],[]
    for index,job in enumerate((single,joint,dual)):
        rows,probe=job.physical(case)
        rows=list(rows)
        Random(15119+decorated).shuffle(rows)
        rows=tuple((tuple(reversed(u)) if k%2 else u,t) for k,(u,t) in enumerate(rows))
        assert not {v for pair,_ in rows for v in pair} & set(probe)
        assert len({v for pair,_ in rows for v in pair})==2*len(rows)
        args=reader,pins,rows
        prior=ComparedPrismReference(*args,weight=weight)
        model=BranchReference(*args,weight=weight)
        if index==0:
            raw={b:w*single.ground_factor for b,w in sender_weights(4,signs,1,False).items()}
        if index==1:
            raw={b:w*constant*2**sum(b) for b,w in sender_weights(4,edges,None,False).items()}
        if index<2:
            refused("activity exceeds one",ReceivedPrivateGates,*args,weight=weight)
            assert sum(raw.values())==prior.g==(47520,2176)[index]
            tallies=[sum(w for b,w in raw.items() if b[0]==v) for v in range(2)]
            assert len(model.shores)==1
            active=model.shores[0].kernel.active
            assert sum(mu==2 for mu in active.values())==(1,4)[index]
        else:
            assert sorted(prior.minima.weights)==sorted(map(sum,bins))
            assert len(model.shores)==2
            tallies=list(map(sum,zip(*bins,strict=True)))
        direct=[sector_count(prior,NamedParityFiber(reader.native,model.ref,rows+((probe,v),)))
                for v in range(2)]
        assert tallies==direct
        repair=MeasuredNativeRepair(*args)
        for k,root in enumerate((simple_vacant_root,vacant_product_root) if index==2 else (vacant_product_root,)):
            work=Cost()
            named=model.draw(Random(7100+80*index+k),work=work,product_root=root)
            assert model.law.energy(spins(model,named))==model.law.floor
            price,word=reader.native.complete(named)
            assert all(word[v]==b for v,b in pins.items())
            assert all(word[u]^word[v]==b for (u,v),b in rows)
            assert literal_loss(case.native.printed,word,set(word))==price
            value=word[probe[0]]^word[probe[1]]
            if index<2:
                taps=tuple((sum(word[v] for v in names)+t)%2 for names,t in job.decoder(case))
                assert raw[taps]>0 and value==taps[0]
            a,b,c=repair.prices.prices(named).actual
            words.append(word)
            expected.append(repeats*(a+b)+c)
            print("draw",index,k,len(rows),model.fiber.lift_count.bit_length()-1,prior.minima.weights,
                  tallies,price,value,work,flush=True)
    other,_=source(tilt=0,switched=True)
    refused("inconsistent heavy corners",BranchReference,reader,pins,other.physical(case)[0],weight=weight)
    for j in (0,2):
        p,n,clauses,costs=checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words[j:j+2])
        assert list(costs)==expected[j:j+2]
        print("all repeated copies",decorated,j,p,n,clauses,costs,flush=True)


def weighted_assignments(weights,edges):
    for bits in product((0,1),repeat=len(weights)):
        mass=prod(weights[v][bits[v]] for v in weights)
        yield bits,mass*prod(t[2*bits[i]+bits[j]] for i,j,t in edges)


def symbolic(v,active,pairs,wrong=False):
    """Unroll true probabilities of every conditional branch, including geometric retry."""
    mu=active[v]
    if not mu:
        return F(0)
    edges=[(u,t) for u,t in pairs[v].items() if u in active]
    total=F(3,4)**len(edges)
    for k,(u,t) in enumerate(edges):
        p0,p1=coefficients(active[u],t)
        env=tilt(v,active,edges,k)
        if wrong:
            env[u]=active[u]
        child=symbolic(u,env,pairs,wrong)
        total *= (p0+(p1-p0)*child)/F(3,4)
    return total/(1-(1-total)*mu/(1+mu))


def local_cases():
    from mixed_signed_prism_block_ratios import condition
    asymmetric=(F(10),F(3),F(5),F(2))
    cases=atoms=misread=0
    worst=F(0)
    for tables in product(((2,1,1,1),(2,1,1,0),asymmetric),repeat=3):
        edges=list(zip((0,1,2),(1,2,0),tables))
        for w in product(((1,1),(1,2)),repeat=3):
            weights=dict(enumerate(w))
            model=BranchKernel(weights,edges)
            exact=dict(weighted_assignments(weights,edges))
            z=sum(exact.values())
            def visit(active,bits,mass):
                nonlocal atoms,misread,worst
                if not active:
                    assert mass*z==exact[bits]
                    atoms+=1
                    return
                v=next(iter(active))
                scalar=active[v]/(1+active[v])
                p=scalar*symbolic(v,active,model.pairs)
                q=scalar*symbolic(v,active,model.pairs,True)
                misread+=int(q!=p)
                worst=max(worst,abs(q-p))
                for b,w in enumerate((1-p,p)):
                    if w:
                        env=active.copy()
                        scale=condition(v,b,env,model.pairs)
                        assert scale>0
                        visit(env,(*bits,b),mass*w)
            visit(model.active,(),F(1))
            cases+=1
    assert misread>0
    print("triangles, positive leaves, changed rows without endpoint scaling, worst error",
          cases,atoms,misread,worst)


def growing():
    for n in (4,6,8,10,12,20):
        job,edges,constant=many(n)
        l,o,t=shape(job)
        verify_incidences((l,o,t),n,len(edges))
        refused("activity exceeds one",PrivateGateShore,l,o,t)
        model=BranchShore(l,o,t)
        try:
            BranchShore(l,o^((1<<l.n)-1),t)
        except EmptyShore:
            pass
        else:
            raise AssertionError("unexpected second shore")
        assert len(model.frame)==n and all(w==2 for w in model.kernel.active.values())
        assert model.scalar*model.kernel.scale==constant*2**len(edges)
        if n<=6:
            assert ThreeFillShore(l,o,t).count==expected_many(n)*constant
        if n<=12:
            direct=sender_weights(n,edges,None,False)
            assert expected_many(n)==sum(m*2**sum(bits) for bits,m in direct.items())
        work=Cost()
        rng=Random(2917)
        for i in range(32):
            x=model.draw_exact(rng,work)
            assert all((x&m).bit_count()%2==b for _,m,b in t)
        print("reversed sites, old edges, count bits, 32 logical draws",n,len(l.ends),
              (expected_many(n)*constant).bit_length(),work)


def root_tests():
    from prism_shore_product_coins import vacant_product_root
    job,bins=dual_source()
    law,old,t=shape(job)
    shores=[BranchShore(law,x,t) for x in (old,old^((1<<law.n)-1))]
    g,h=map(sum,bins)
    assert (g,h)==(1509921,7232409)
    for method in (simple_vacant_root,vacant_product_root):
        work=Cost()
        rng=Random(1237)
        count=sum(choose_shore(shores,rng,work,method) is shores[0] for _ in range(1024))
        print(method.__name__,"first in 1024, true, work",count,F(g,g+h),work)


if __name__=="__main__":
    for arg in sys.argv[1:] or ("local","bare","decorated"):
        if arg=="local":
            local_cases()
            growing()
            root_tests()
        elif arg in ("bare","decorated"):
            physical(arg=="decorated")
        else:
            raise ValueError(arg)
