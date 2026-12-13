"""Two numbered laws in the same occupied edges. The sender's graphs stay private."""

from fractions import Fraction as F
from itertools import combinations,product
from math import prod
from random import Random
import sys

import networkx as nx

from check_mixed_private_gates_on_the_numbered_prism import refused,shape
from mixed_private_gates_from_received_prism_observations import eliminate_private,group_core
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore,port_tables,remove_forced,
)
from required_cliques_in_signed_measured_prism_conflicts import ConflictShore
from scaling_conflicting_ports_in_the_numbered_prism import ScaledShore
from signed_prism_ports_as_general_perfect_matchings import GeneralShore
from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedPrism, ThreeFillShore


def layers(first,second,*,broken=False):
    """Allocate 2m source copies and 2m exact-one services independently in each half."""
    assert first.number_of_edges()==second.number_of_edges()
    used=4*first.number_of_edges()
    prism=nx.circular_ladder_graph(2*((used+5)//6))
    order=list(prism.edges())
    color=nx.bipartite.color(prism)
    checks=[]
    taps=[]
    for shore,graph in enumerate((first,second)):
        assert set(graph)==set(range(len(graph))) and not nx.number_of_selfloops(graph)
        def active(e):
            return len(prism)+12*e+5*(1-(color[order[e][0]]^shore))
        vertices={}
        cursor=0
        for v in range(len(graph)):
            count=graph.degree(v)
            assert count>=3
            chain=list(map(active,range(cursor,cursor+count)))
            cursor+=count
            for i,(a,b) in enumerate(zip(chain,chain[1:])):
                checks.append((a+2,b+3,1^int(broken and not shore and v==i==0)))
            if not shore:
                taps.append((chain[0]+3,1))
            vertices[v]=[(a+4,1) for a in chain[1:]]+[(chain[-1]+2,0)]
        for u,v in graph.edges():
            left,right=active(cursor),active(cursor+1)
            cursor+=2
            a,x=vertices[u].pop()
            b,y=vertices[v].pop()
            checks.extend(((a,left+5,x),(b,right+6,y),(left+3,right+5,1)))
        assert cursor==used and not any(vertices.values())
    assert all(v not in (a,b) for v,_ in taps for a,b,t in checks)
    assert len({v for a,b,t in checks for v in (a,b)})==2*len(checks)
    return GuardedPrism(None,prism,tuple(checks),tuple(taps),used//2,len(order)-used,taps[0])


def small(broken):
    other=nx.MultiGraph([(u,u+1) for u in (0,2) for i in range(3)])
    return layers(nx.complete_graph(4),other,broken=broken)


def observed_layers(job):
    law,old,rows=shape(job)
    return law,[old,old^((1<<law.n)-1)],rows


def tiny():
    from absorbing_incidence_weights_on_measured_prism_pairs import AbsorbedShore
    from reading_independent_set_laws_from_numbered_prism_measurements import PrismConflictLaw
    for broken in (False,True):
        job=small(broken)
        l,shores,t=observed_layers(job)
        l.field=0
        cols=[0]*(l.n+12*len(l.ends))
        target=0
        for i,(a,b,x) in enumerate(job.checks):
            cols[a]|=1<<i
            cols[b]|=1<<i
            target|=x<<i
        refused("stated edge parities",PrismConflictLaw,l,cols,target)
        refused("no consistent occupation gauge",ConflictShore,l,shores[0],t)
        refused("more than two nonunary",GeneralShore,l,shores[0],t)
        refused("activity outside",ScaledShore,l,shores[0],t)
        for j,o in enumerate(shores):
            expected=([256,64],[576,0])[j] if not broken else ([32,512],[0,0])[j]
            bins=[ThreeFillShore(l,o,t+((None,1<<job.probe[0],job.probe[1]^b),)).count for b in (0,1)]
            assert expected==bins
            try:
                r=AbsorbedShore(l,o,t)
            except EmptyShore:
                assert not sum(expected)
                continue
            assert sum(expected)>0
            if j==0:
                assert r.constant==64<<int(broken)
                assert sorted(r.raw)==[2 if broken else 8,8,8,8]
                assert sorted(r.activity)==[F(1,4) if broken else 1,1,1,1]
            approx=r.mass(F(1,32768))
            assert abs(approx-sum(expected))<F(1,1000)
            for seed in range(48):
                word=r.draw(F(1,32768),Random(109+seed))
                assert all((word&m).bit_count()%2==b for _,m,b in t)
                if j==0:
                    bits=[(word>>v&1)^x for v,x in job.taps]
                    bits[0]^=broken
                    assert sum(bits)<=1
            print("edit, shore, direct bins, scalar, activity, mass",broken,j,bins,
                  r.constant,list(map(str,r.activity)),float(approx))


def torus(side):
    g=nx.convert_node_labels_to_integers(nx.grid_2d_graph(side,side,periodic=True))
    for i in range(len(g)//2):
        g.add_edge(i,i+len(g)//2)
    assert all(d==5 for _,d in g.degree())
    return g


def growing():
    from absorbing_incidence_weights_on_measured_prism_pairs import AbsorbedShore
    for side in (4,6,8):
        g=torus(side)
        job=layers(g,g)
        # On the unused shore the two passive private endpoints now both read zero.
        # The chosen shore is unchanged after swapping two active indicators.
        rows=list(job.checks)
        i=sum(d-1 for v,d in g.degree())+2
        a,b,x=rows[i]
        rows[i]=a+3,b,x
        job.checks=tuple(rows)
        l,shores,t=observed_layers(job)
        refused("no consistent occupation gauge",ConflictShore,l,shores[0],t)
        refused("activity outside",ScaledShore,l,shores[0],t)
        r=AbsorbedShore(l,shores[0],t)
        try:
            AbsorbedShore(l,shores[1],t)
        except EmptyShore:
            pass
        else:
            raise AssertionError("the inactive shore survived")
        assert r.raw==(32,)*len(g)
        assert r.activity==(1,)*len(g)
        assert r.constant==3**job.spare*2**g.number_of_edges()
        assert len(r.trace)==g.number_of_edges()
        assert set(map(frozenset,r.graph.edges()))==set(map(frozenset,g.edges()))
        assert not r.sectors.exceptions
        unit=r.sectors.sectors[0].unit
        word=r.draw(F(1,4096*len(g)),Random(1601+side))
        assert all((word&m).bit_count()%2==b for _,m,b in t)
        bits=[(word>>v&1)^x for v,x in job.taps]
        assert all(bits[v]+bits[w]<=1 for v,w in g.edges())
        print("side, sites, factors, old edges, occupied, recursion",side,len(g),g.number_of_edges(),
              len(l.ends),sum(bits),unit.stats,flush=True)


def physical(decorated):
    from absorbing_incidence_weights_on_measured_prism_pairs import AbsorbedReference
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
        independent_set_print,triangle_rich_cubic,
    )
    from reading_independent_set_laws_from_numbered_prism_measurements import MeasuredIndependentSetReference
    from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
    from required_cliques_in_signed_measured_prism_conflicts import ReceivedModuleReference
    from scaling_conflicting_ports_in_the_numbered_prism import ScaledReference
    from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference

    jobs=[small(t) for t in (False,True)]
    rich,_=triangle_rich_cubic(jobs[0].prism)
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
    left,right=[job.physical(case) for job in jobs]
    assert left[1]==right[1] and [p for p,b in left[0]]==[p for p,b in right[0]]
    assert sum(x!=y for x,y in zip(left[0],right[0],strict=True))==1
    for i,(job,(rows,probe)) in enumerate(zip(jobs,(left,right),strict=True)):
        rows=list(rows)
        Random(15119+decorated).shuffle(rows)
        rows=tuple((tuple(reversed(u)) if k%2 else u,t) for k,(u,t) in enumerate(rows))
        assert not {v for pair,_ in rows for v in pair} & set(probe)
        assert not set(probe) & set(pins)
        assert len({v for pair,_ in rows for v in pair})==2*len(rows)
        args=reader,pins,rows
        refused("stated edge parities",MeasuredIndependentSetReference,*args,weight=weight)
        refused("no consistent occupation gauge",ReceivedModuleReference,*args,weight=weight)
        refused("activity outside",ScaledReference,*args,weight=weight)
        prior=ComparedPrismReference(*args,weight=weight)
        model=AbsorbedReference(*args,weight=weight)
        assert sorted(prior.minima.weights)==([0,544] if i else [320,576])
        direct=[sector_count(prior,NamedParityFiber(reader.native,prior.ref,rows+((probe,v),)))
                for v in (0,1)]
        assert direct==([32,512] if i else [832,64])
        for a,b in product((0,1),repeat=2):
            fiber=NamedParityFiber(reader.native,prior.ref,rows+(((probe[0],),a),((probe[1],),b)))
            assert 2*fiber.lift_count==model.fiber.lift_count
            assert sector_count(prior,fiber)==direct[a^b]
        recovered=sorted(s.mass(F(1,32768)) for s in model.shores)
        for p,q in zip(recovered,sorted(v for v in prior.minima.weights if v),strict=True):
            assert abs(p-q)<F(1,1000)
        active,=[s for s in model.shores if s.roots]
        assert sorted(active.raw)==[2 if i else 8,8,8,8]
        assert active.constant==64<<i
        assert sorted(active.activity)==[F(1,4) if i else 1,1,1,1]
        repair=MeasuredNativeRepair(*args)
        named=model.draw(Random(3582+101*i),epsilon=F(1,64))
        spin=spins(model,named)
        assert model.law.energy(spin)==model.law.floor
        price,word=reader.native.complete(named)
        assert all(word[v]==b for v,b in pins.items())
        assert all(word[u]^word[v]==b for (u,v),b in rows)
        assert literal_loss(case.native.printed,word,set(word))==price
        flag=word[probe[0]]^word[probe[1]]
        bits=[(sum(word[v] for v in names)+t)%2 for names,t in job.decoder(case)]
        assert bits[0]==flag
        if spin&((1<<model.law.n)-1)==active.old:
            bits[0]^=i
            assert sum(bits)<=1
        else:
            assert not i and not any(bits)
        a,b,c=repair.prices.prices(named).actual
        words.append(word)
        expected.append(repeats*(a+b)+c)
        print("edit, pairs, lifts log2, old, recovered, bins, flag, price",
              i,len(rows),model.fiber.lift_count.bit_length()-1,prior.minima.weights,
              list(map(float,recovered)),direct,flag,price,flush=True)
    p,n,clauses,costs=checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert list(costs)==expected
    print("all repeated copies",decorated,p,n,clauses,costs,flush=True)


if __name__=="__main__":
    for arg in sys.argv[1:] or ("local","bare","decorated"):
        if arg=="local":
            tiny()
            growing()
        elif arg in ("bare","decorated"):
            physical(arg=="decorated")
        else:
            raise ValueError(arg)
