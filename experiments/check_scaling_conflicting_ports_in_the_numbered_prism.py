"""Exact tables, incompatible preferred signs and full received clause tests for positive scaling."""

from fractions import Fraction as F
from itertools import combinations,product
from math import comb,prod
from random import Random
import sys

import networkx as nx

from check_mixed_private_gates_on_the_numbered_prism import (
    dual_source, refused, sender_weights, shape, source,
)
from disjoint_name_pairs_at_the_original_planar_sat_floor import port_layout
from mixed_signed_prism_block_ratios import condition
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore
from scaling_conflicting_ports_in_the_numbered_prism import (
    ScaledShore, ScaledReference, endpoints, fifth_vacancy_root,
)
from subcritical_draws_on_reversed_prism_activities import (
    BranchReference, BranchShore, Cost, choose_shore, tilt,
)
from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedPrism, ThreeFillShore


def crossing(k):
    """k disjoint conflicts. Hard zeros force every frame. Size two uses the old K4 host."""
    if k!=2 and (k<3 or k%2==0):
        raise ValueError("two or odd k >= 3")
    links=[(i,j,int(i+k!=j),int(i+k==j)) for i in range(k) for j in range(k,2*k)]
    links.extend((i,j,int(k!=2 and (i,j)==(k,k+1)),0) for i,j in combinations(range(k,2*k),2))
    if k==2:
        links.append((0,1,1,0))
    services=[((u,f),(v,0)) for u,v,s,f in links]
    m=len(links)
    minimum=port_layout(2*k,services,reserve=0)
    used=3+minimum[3]+m
    side=2*((used+m+5)//6)
    job=GuardedPrism(None,*port_layout(2*k,services,side,reserve=0))
    order=list(job.prism.edges())
    color=nx.bipartite.color(job.prism)
    checks=list(job.checks[:-2*m])
    for i,(_,_,s,_) in enumerate(links):
        a,b,x=job.checks[-2*m+2*i]
        c,d,y=job.checks[-2*m+2*i+1]
        right=len(job.prism)+12*(used+i)+5*(1-color[order[used+i][0]])
        checks.extend(((a,b,x),(c,right+6,y),(d,right+5,s)))
    job.checks=tuple(checks)
    job.spare-=m
    assert job.spare>=0 and len({v for a,b,_ in checks for v in (a,b)})==2*len(checks)
    return job,links


def crossed_count(k):
    assert k>=3
    result=0
    for j in range(k+1):
        how=comb(k,j)-(comb(k-2,j-2) if j>=2 else 0)
        present=2**(k-j)+int(j==1)
        absent=2**max(0,k-j-1)+2*int(j==0)
        result+=how*2**comb(k-j,2)*present**j*absent**(k-j)
    return result


def mass(bits,links):
    return prod(sum((bits[u]^f)+x<=1 and bits[v]+(x^s)<=1 for x in (0,1))
                for u,v,s,f in links)


def dual_conflict():
    job,_=dual_source()
    # Complement the first active service using a different physical port. On the passive
    # shore the new contact is still satisfied identically, including its opposite sign.
    a,b,x=job.checks[4]
    job.checks=job.checks[:4]+((a,b+3,x^1),)+job.checks[5:]
    return job


def raw_cases():
    old,edges=source(tilt=0,switched=True)
    one={b:w*old.ground_factor for b,w in sender_weights(4,edges,0,True).items()}
    pair,links=crossing(2)
    two={b:pair.ground_factor*mass(b,links) for b in product(range(2),repeat=4)}
    dual=dual_conflict()
    for job,raw in ((old,one),(pair,two)):
        bins=[sum(m for b,m in raw.items() if b[0]==i) for i in (0,1)]
        yield job,raw,[bins,[0,0]]
    yield dual,None,[[753300,97281],[0,7232409]]


def normalized_mean(v,active,pairs):
    mu=active[v]
    if not mu:
        return F(0)
    edges=[(u,t) for u,t in pairs[v].items() if u in active]
    value=F(1)
    for i,(u,t) in enumerate(edges):
        a,b=endpoints(active[u],t)
        m=normalized_mean(u,tilt(v,active,edges,i),pairs)
        value*=a+(b-a)*m
    return value*(1+mu)/(1+mu*value)


def ground_mass(shore,bits):
    oriented={v:bits[v]^f for v,f in shore.frame.items()}
    active=shore.kernel.active.copy()
    z=shore.scalar*shore.kernel.scale
    prob=F(1)
    for v,x in oriented.items():
        p=active[v]/(1+active[v])*normalized_mean(v,active,shore.kernel.pairs)
        prob*=p if x else 1-p
        z*=condition(v,x,active,shore.kernel.pairs)
    return z,prob


def direct():
    for index,(job,raw,bins) in enumerate(raw_cases()):
        l,o,t=shape(job)
        refused("inconsistent heavy corners",BranchShore,l,o,t)
        shores=[]
        for shore,expected in zip([o,o^((1<<l.n)-1)],bins):
            assert ThreeFillShore(l,shore,t).count==sum(expected)
            assert [ThreeFillShore(l,shore,t+((None,1<<job.probe[0],job.probe[1]^b),)).count
                    for b in (0,1)]==expected
            if not sum(expected):
                refused_shore(l,shore,t)
                continue
            r=ScaledShore(l,shore,t)
            shores.append(r)
            if raw:
                for bits,w in raw.items():
                    z,p=ground_mass(r,bits)
                    assert z==w and p*sum(expected)==w
        if raw:
            assert bins[0]==([38880,14688],[45360,11664])[index]
            assert max(shores[0].kernel.active.values())==4
            if index==0:
                for b,z in enumerate(bins[0]):
                    pinned=t+((None,1<<job.probe[0],job.probe[1]^b),)
                    base=BranchShore(l,o,pinned)
                    assert not base.kernel.active and base.scalar*base.kernel.scale==z
        else:
            work=Cost()
            rng=Random(3097)
            hits=sum(choose_shore(shores,rng,work,fifth_vacancy_root) is shores[0] for _ in range(1024))
            print("two-shore choices in 1024, true fraction, scaled calls",hits,F(sum(bins[0]),sum(map(sum,bins))),work.scaled)
        print("probe bins, activities",bins,[[int(a) if a.denominator==1 else str(a) for a in s.kernel.active.values()] for s in shores])


def refused_shore(l,o,t):
    try:
        ScaledShore(l,o,t)
    except EmptyShore:
        return
    raise AssertionError("groundless shore accepted")


def growing():
    for k in (3,5,7,9,13):
        job,links=crossing(k)
        l,o,t=shape(job)
        refused("inconsistent heavy corners",BranchShore,l,o,t)
        r=ScaledShore(l,o,t)
        refused_shore(l,o^((1<<l.n)-1),t)
        assert list(r.kernel.active.values())==[4]*k+[2]*k
        assert len(r.trace)==len(links)
        assert r.scalar*r.kernel.scale==job.ground_factor*2**(len(links)-k)
        for u,v,s,f in links:
            a,b,c,d=r.kernel.pairs[u][v]
            assert (b/a,c/a,d/a)==(F(1,2),F(1,2),F(1,8) if f else F(1-s,2))
        count=crossed_count(k)*job.ground_factor
        if k<=5:
            assert count==job.ground_factor*sum(mass(bits,links) for bits in product(range(2),repeat=2*k))
        if k==3:
            assert count==ThreeFillShore(l,o,t).count
        rng=Random(5521)
        work=Cost()
        for _ in range(32):
            draw=r.draw_exact(rng,work)
            assert all((draw&m).bit_count()%2==v for _,m,v in t)
            assert mass(tuple(((draw>>v)&1)^x for v,x in job.taps),links)>0
        print("conflicts, pairs, count bits, 32 words, calls",k,len(links),count.bit_length(),work.calls)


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
    from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
    from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference
    cases=list(raw_cases())
    rich,_=triangle_rich_cubic(cases[0][0].prism)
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
    for i,(job,raw,bins) in enumerate(cases):
        rows,probe=job.physical(case)
        rows=list(rows)
        Random(15119+decorated).shuffle(rows)
        rows=tuple((tuple(reversed(u)) if k%2 else u,t) for k,(u,t) in enumerate(rows))
        assert not {v for pair,_ in rows for v in pair} & set(probe)
        assert len({v for pair,_ in rows for v in pair})==2*len(rows)
        args=reader,pins,rows
        prior=ComparedPrismReference(*args,weight=weight)
        refused("inconsistent heavy corners",BranchReference,*args,weight=weight)
        model=ScaledReference(*args,weight=weight)
        assert sorted(prior.minima.weights)==sorted(map(sum,bins))
        direct=[sector_count(prior,NamedParityFiber(reader.native,prior.ref,rows+((probe,v),)))
                for v in (0,1)]
        assert direct==[sum(row) for row in zip(*bins,strict=True)]
        if i==0:
            for b,z in enumerate(direct):
                baseline=BranchReference(reader,pins,rows+((probe,b),),weight=weight)
                branch,=baseline.shores
                assert not branch.kernel.active and branch.scalar*branch.kernel.scale==z
        if raw:
            s,=model.shores
            assert sum(v==4 for v in s.kernel.active.values())==i+1
        else:
            assert len(model.shores)==2
        repair=MeasuredNativeRepair(*args)
        for k in range(2 if not raw else 1):
            work=Cost()
            named=model.draw(Random(3900+20*i+k),work=work)
            assert model.law.energy(spins(model,named))==model.law.floor
            price,word=reader.native.complete(named)
            assert all(word[v]==b for v,b in pins.items())
            assert all(word[u]^word[v]==b for (u,v),b in rows)
            assert literal_loss(case.native.printed,word,set(word))==price
            value=word[probe[0]]^word[probe[1]]
            if raw:
                taps=tuple((sum(word[v] for v in names)+t)%2 for names,t in job.decoder(case))
                assert raw[taps]>0 and value==taps[0]
            a,b,c=repair.prices.prices(named).actual
            words.append(word)
            expected.append(repeats*(a+b)+c)
            print("draw",i,k,len(rows),prior.minima.weights,direct,price,value,work,flush=True)
    for j in (0,2):
        p,n,clauses,costs=checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words[j:j+2])
        assert list(costs)==expected[j:j+2]
        print("all repeated copies",decorated,j,p,n,clauses,costs,flush=True)


if __name__=="__main__":
    for arg in sys.argv[1:] or ("local","bare","decorated"):
        if arg=="local":
            direct()
            growing()
        elif arg in ("bare","decorated"):
            physical(arg=="decorated")
        else:
            raise ValueError(arg)
