"""Hidden shared ports on actual numbered signed prisms. The sender never supplies the roles."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
from types import SimpleNamespace
import sys

import networkx as nx

from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins
from disjoint_name_pairs_at_the_original_planar_sat_floor import port_layout
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, MatchingShore, port_tables, remove_forced,
)
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from two_unmeasured_sat_names_in_a_parsimonious_prism import (
    ComparedPrismReference, GuardedPrism, ThreeFillShore,
)


def source(n=4, tilt=None, switched=False, side=None):
    """Keep one unobserved third port at each of two paired exact-one services."""
    edges = [(i,j,int(i<n//2<=j)) for i,j in combinations(range(n),2)]
    m = len(edges)
    relations = [((i,0),(j,0)) for i,j,s in edges]
    minimum = port_layout(n,relations,reserve=0)
    used = minimum[0].number_of_edges()-minimum[4]
    if side is None:
        side = 2*((used+m+int(tilt is not None)+5)//6)
    job = GuardedPrism(None,*port_layout(n,relations,side,reserve=0))
    oldedges = list(job.prism.edges())
    color = nx.bipartite.color(job.prism)
    def active(e):
        return len(job.prism)+12*e+5*(1-color[oldedges[e][0]])
    checks = list(job.checks[:-2*m])
    for k,(_,_,s) in enumerate(edges):
        a,b,x = job.checks[-2*m+2*k]
        c,d,y = job.checks[-2*m+2*k+1]
        assert d==b+1 and b==active(used-m+k)+5
        right = active(used+k)
        checks.extend(((a,b,x^int(switched and k==0)),(c,right+6,y),(d,right+5,s)))
    job.spare -= m
    if tilt is not None:
        assert n==4
        # Vertex 1 has two source edges. Its fourth and last port has offset zero.
        checks.append((active(6)+2,active(used+m)+3,tilt))
        job.spare -= 1
    assert job.spare >= 0 and len({x for u,v,_ in checks for x in (u,v)})==2*len(checks)
    assert all(job.probe[0] not in pair[:2] for pair in checks)
    job.checks = tuple(checks)
    return job,edges


def shape(job):
    fake = SimpleNamespace(ends=tuple(job.prism.edges()),n=len(job.prism))
    shore = sum(1<<u for u,c in nx.bipartite.color(job.prism).items() if c)
    logical = tuple((None,(1<<a)|(1<<b),x) for a,b,x in job.checks)
    return fake,shore,logical


def refused(expected,algorithm,*args,**kwargs):
    try:
        algorithm(*args,**kwargs)
    except ValueError as exc:
        if expected not in str(exc):
            raise
        return str(exc)
    raise AssertionError("uncertified input unexpectedly accepted")


def sender_weights(n,edges,tilt,switched):
    result = {}
    for bits in product((0,1),repeat=n):
        p = 1 if tilt is None else (2 if bits[1]==tilt else 1)
        for k,(i,j,s) in enumerate(edges):
            a,c = bits[i]^int(switched and k==0),bits[j]
            p *= sum(a+x<=1 and c+(x^s)<=1 for x in (0,1))
        result[bits] = p
    return result


def actual(decorated):
    from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
    from check_registered_cyclic_planar_sat_words import checked_repeated_words
    from conditioning_on_exceptional_vertices_in_numbered_prism_laws import exception_reference
    from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
    from check_two_unmeasured_names_in_a_guarded_sat_prism import sector_count
    from perfect_matchings_in_received_exact_one_prism_ports import ReceivedMatchingReference
    from mixed_private_gates_from_received_prism_observations import ReceivedPrivateGates
    jobs = [source(tilt=t,switched=s) for t,s in ((None,False),(0,False),(1,False),(0,True))]
    rich,_ = triangle_rich_cubic(jobs[0][0].prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=15919+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(9553)))
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    digest=stream_digest(case.native.printed)
    assert digest==("2dd1f5238e0a62fd20e40e040af315423b350b58d9546db0b57680c0c027efa5",
                    "f8a48dbe38bdb30d1b251d3ee96499a79bad73914b5e0462361f3d3f51b1b556")[decorated]
    print("input",decorated,len(case.native.printed),digest,repeats,flush=True)
    dual_control(reader,case,pins,weight,repeats)
    obs = [job.physical(case)[0] for job,edges in jobs]
    for index in (2,3):
        assert tuple(u for u,t in obs[1]) == tuple(u for u,t in obs[index])
        assert sum(x!=y for x,y in zip(obs[1],obs[index],strict=True)) == 1
    words,expected,exact_words,exact_prices = [],[],[],[]
    for index,(job,edges) in enumerate(jobs):
        rows,pair = job.physical(case)
        rows = list(rows)
        Random(15119+decorated).shuffle(rows)
        rows = tuple((tuple(reversed(u)) if k%2 else u,t) for k,(u,t) in enumerate(rows))
        assert len({v for u,_ in rows for v in u})==2*len(rows)
        assert not set(pair)&{v for u,_ in rows for v in u}
        args = reader,pins,rows
        base = ComparedPrismReference(*args,weight=weight)
        from signed_prism_ports_as_general_perfect_matchings import GeneralMatchingReference
        from all_matching_sizes_on_measured_sat_prism_ports import ReceivedMonomerReference
        refused("two nonunary incidences",GeneralMatchingReference,*args,weight=weight)
        refused("more than two resource cliques",ReceivedMonomerReference,*args,weight=weight)
        target = sender_weights(4,edges,(None,0,1,0)[index],index==3)
        assert sum(target.values())*job.ground_factor == base.g
        assert sorted(base.minima.weights)==[0,base.g]
        assert base.g == (129600,82080,47520,53568)[index]
        if index>=2:
            msg = refused(("activity exceeds one","inconsistent heavy corners")[index-2],
                          ReceivedPrivateGates,*args,weight=weight)
            print("certified refusal",index,msg,base.g,flush=True)
            continue
        reject1 = refused("not a signed exact-one",ReceivedMatchingReference,*args,weight=weight)
        reject2 = refused("unexpected measured logical site" if decorated else "stated edge parities",
                          exception_reference,*args,weight=weight)
        model = ReceivedPrivateGates(*args,weight=weight)
        shore, = model.shores
        assert len(shore.trace)==6 and len(shore.frame)==4
        assert shore.mass(F(1,256)) == base.g
        assert len(model.empty_reasons)==1
        bins = []
        for val in (0,1):
            f = NamedParityFiber(reader.native,model.ref,rows+((pair,val),))
            bins.append(sector_count(model,f))
        assert bins==[job.ground_factor*sum(p for b,p in target.items() if b[0]==val) for val in (0,1)]
        chosen = model.draw(Random(5103+index),epsilon=F(1,32))
        assert model.law.energy(spins(model,chosen))==model.law.floor
        price,word=reader.native.complete(chosen)
        assert all(word[v]==b for v,b in pins.items())
        assert all(word[u]^word[v]==b for (u,v),b in rows)
        assert literal_loss(case.native.printed,word,set(word))==price
        taps = tuple((sum(word[v] for v in names)+t)%2 for names,t in job.decoder(case))
        assert target[taps] and taps[0]==word[pair[0]]^word[pair[1]]
        actual_price = MeasuredNativeRepair(*args).prices.prices(chosen).actual
        expected.append(repeats*sum(actual_price[:2])+actual_price[2])
        words.append(word)
        from exact_draws_by_interval_refinement_on_mixed_prism_ports import Work
        work = Work()
        exact = model.draw_exact(Random(879+index),work)
        assert model.law.energy(spins(model,exact))==model.law.floor
        value,x = reader.native.complete(exact)
        assert all(x[v]==b for v,b in pins.items())
        assert all(x[u]^x[v]==b for (u,v),b in rows)
        assert literal_loss(case.native.printed,x,set(x))==value
        xtaps = tuple((sum(x[v] for v in names)+t)%2 for names,t in job.decoder(case))
        assert target[xtaps] and xtaps[0]==x[pair[0]]^x[pair[1]]
        ca,cb,cc = MeasuredNativeRepair(*args).prices.prices(exact).actual
        exact_prices.append(repeats*(ca+cb)+cc)
        exact_words.append(x)
        print("exact single",decorated,index,xtaps,value,work,flush=True)
        print("raw",decorated,index,len(rows),pair,len(model.fiber.logical),len(model.fiber.lanes),
              model.fiber.lift_count.bit_length()-1,base.minima.weights,
              [s.width for s in base.minima.shores],bins,taps,price,reject1,reject2,flush=True)
    p,n,clauses,scores = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
    assert list(scores)==expected
    print("all copies",decorated,p,n,clauses,scores,flush=True)
    p,n,clauses,scores = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,exact_words)
    assert list(scores)==exact_prices
    print("exact copies",decorated,p,n,clauses,scores,flush=True)


def dual_source():
    """Two overlapping layouts. On the other old shore every measured digit is constant."""
    job,_ = source()
    prism = job.prism
    color = nx.bipartite.color(prism)
    oldedges = list(prism.edges())
    checks = []
    totals = []
    for opposite in (0,1):
        def active(e):
            return len(prism)+12*e+5*(1-(color[oldedges[e][0]]^opposite))
        available = []
        for u in range(4):
            a,b = active(2*u),active(2*u+1)
            checks.append((a+2,b+3,1))
            available.append([a+3,a+4,b+4])
        if not opposite:
            job.probe = (active(1)+2,1)
        adj = list(combinations(range(4),2))[:6-opposite]
        for k,(u,v) in enumerate(adj):
            left,right = active(8+2*k),active(9+2*k)
            checks.extend(((available[u].pop(),left+3,0),
                           (available[v].pop(),right+3,0),(left+5,right+5,0)))
        leaves = len(oldedges)-8-2*len(adj)
        law = sender_weights(4,[(u,v,0) for u,v in adj],None,False)
        bins = [3**leaves * sum(w*4**bits.count(0) for bits,w in law.items()
                              if int(opposite or bits[0])==bit) for bit in range(2)]
        totals.append(bins)
    job.checks = tuple(checks)
    assert len({x for u,v,h in checks for x in (u,v)})==2*len(checks)
    return job,totals


def dual_control(reader,case,pins,weight,repeats):
    from mixed_private_gates_from_received_prism_observations import ReceivedPrivateGates
    from check_two_unmeasured_names_in_a_guarded_sat_prism import sector_count
    from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
    from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
    job,expected=dual_source()
    rows,probe=job.physical(case)
    assert len({v for pair,_ in rows for v in pair})==2*len(rows)
    assert not set(probe)&{v for pair,_ in rows for v in pair}
    args=reader,pins,rows
    model=ReceivedPrivateGates(*args,weight=weight)
    reference=ComparedPrismReference(*args,weight=weight)
    actual=[s.mass(F(1,256)) for s in model.shores]
    assert sorted(actual)==sorted(map(sum,expected)) and actual==reference.minima.weights
    bins=[sector_count(model,NamedParityFiber(reader.native,model.ref,rows+((probe,bit),))) for bit in (0,1)]
    assert bins==list(map(sum,zip(*expected,strict=True)))
    from exact_draws_by_interval_refinement_on_mixed_prism_ports import Work
    work=Work()
    samples=(model.draw(Random(8760),epsilon=F(1,32)),model.draw_exact(Random(8761),work))
    for named in samples:
        assert model.law.energy(spins(model,named))==model.law.floor
    hot=collision_tape(model,spins(model,samples[1]))
    repair=MeasuredNativeRepair(*args)
    hvalue,hword=reader.native.complete(hot)
    assert all(hword[v]==b for v,b in pins.items())
    assert all(hword[u]^hword[v]==b for (u,v),b in rows)
    assert literal_loss(case.native.printed,hword,set(hword))==hvalue
    print("two global comparisons rejected then accepted, gap, base price",
          model.law.energy(spins(model,hot))-model.law.floor,hvalue,flush=True)
    physical,p,clauses,costs=score_pair(reader,case,pins,rows,repeats,samples,repair)
    shifts=[word[probe[0]]^word[probe[1]] for word in physical]
    print("dual shores",expected,list(map(int,actual)),bins,p,clauses,costs,shifts,work,flush=True)


def verify_incidences(args,n,m):
    from collections import Counter
    from signed_prism_ports_as_general_perfect_matchings import GeneralShore, recovered_rows, choices_for
    from all_matching_sizes_on_measured_sat_prism_ports import MonomerShore
    tables,roots,eqns=recovered_rows(*args)
    selected=[t for t in tables if len(t.roots)>1]
    assert not eqns and len(selected)==2*m
    for t in selected:
        _,choices=choices_for(t)
        assert len(t.roots)==2 and len(choices)==3
    hits=Counter(r for t in selected for r in t.roots)
    assert Counter(hits.values())=={n-1:n,2:m}
    refused("not a signed exact-one",MatchingShore,*args)
    refused("two nonunary incidences",GeneralShore,*args)
    refused("more than two resource cliques",MonomerShore,*args)


def growing():
    from math import comb
    from check_exact_thermal_and_occupied_prism_draws_on_numbered_sat import GateGraph
    from mixed_private_gates_from_received_prism_observations import PrivateGateShore
    from exact_draws_by_interval_refinement_on_mixed_prism_ports import Work
    for n in (4,6,8,12,16,20):
        job,edges=source(n)
        l,o,t=shape(job)
        verify_incidences((l,o,t),n,len(edges))
        # Withhold the original row ordering, first change the binary basis.
        rows = list(t)
        rng = Random(21153+n)
        for _ in range(2*len(rows)):
            i,j = rng.sample(range(len(rows)),2)
            rows[i] = None,rows[i][1]^rows[j][1],rows[i][2]^rows[j][2]
        rng.shuffle(rows)
        other = o^((1<<l.n)-1)
        try:
            PrivateGateShore(l,other,rows)
        except EmptyShore:
            pass
        else:
            raise AssertionError("included the inactive shore")
        model=PrivateGateShore(l,o,rows)
        assert len(model.frame)==n and len(model.trace)==len(edges)
        assert model.scalar*model.kernel.scale==job.ground_factor*2**comb(n,2)
        assert all(x==1 for x in model.kernel.active.values())
        if n<=8:
            explicit=GateGraph(n,edges).job
            other_layout=PrivateGateShore(*shape(explicit))
            assert len(other_layout.frame)==n and len(other_layout.trace)==3*len(edges)
            assert other_layout.scalar*other_layout.kernel.scale==explicit.ground_factor*2**len(edges)
            assert (other_layout.mass(F(1,32))/explicit.ground_factor==
                    model.mass(F(1,32))/job.ground_factor)
        z=job.ground_factor*(2**comb(n,2)+2*sum(comb(n//2,k)*2**comb(n-k,2)
                                              for k in range(1,n//2+1)))
        error=abs(model.mass(F(1,32))/z-1)
        assert error<=F(1,32)
        work=Work()
        for levels in (0,2,4):
            a,b=model.mass_interval(levels,work)
            assert a<=z<=b
        full=model.draw_exact(rng,work)
        assert all((full&mask).bit_count()%2==rhs for _,mask,rhs in t)
        # A single internal link sign changes the parity of some but not all
        # triangle cycles. No flips can make all residual determinants agree.
        alt=list(t)
        link=len(t)-3*len(edges)+2
        _,mask,target=alt[link]
        alt[link]=(None,mask,1-target)
        mixed=PrivateGateShore(l,o,alt)
        lost=sum(comb(n//2-2,k-2)*2**comb(n-k,2) for k in range(2,n//2+1))
        z2=z-job.ground_factor*lost
        assert abs(mixed.mass(F(1,32))/z2-1)<=F(1,32)
        def negative(u,v):
            a,b,c,d=mixed.kernel.pairs[u][v]
            return a*d < b*c
        assert {negative(u,v)^negative(v,w)^negative(w,u)
                for u,v,w in combinations(mixed.frame,3)}=={0,1}
        if n<=6:
            assert ThreeFillShore(l,o,alt).count==z2
        sampled=mixed.draw_exact(rng,work)
        assert all((sampled&mask).bit_count()%2==rhs for _,mask,rhs in alt)
        print("core, centers, old edges, count bits, relative error, interval nodes",
              n,len(model.trace),len(l.ends),z.bit_length(),float(error),work.nodes)
    for i,(tilt,switch) in enumerate(((None,False),(0,False),(1,False),(0,True))):
        job,edges=source(tilt=tilt,switched=switch)
        args=shape(job)
        verify_incidences(args,4,len(edges))
        z=ThreeFillShore(*args).count
        law=sender_weights(4,edges,tilt,switch)
        assert z==sum(law.values())*job.ground_factor
        if i<2:
            s=PrivateGateShore(*args)
            assert s.mass(F(1,256))==z
            assert [sum(p for bits,p in law.items() if bits[0]==b) for b in (0,1)] in ([90,10],[172,18])
        else:
            refused(("activity exceeds one","inconsistent heavy corners")[i-2],PrivateGateShore,*args)


def thresholds():
    from mixed_private_gates_from_received_prism_observations import PrivateGateShore,exact_shore
    from exact_draws_by_interval_refinement_on_mixed_prism_ports import Work
    job,bins=dual_source()
    law,old,t=shape(job)
    shores=[PrivateGateShore(law,o,t) for o in (old,old^((1<<law.n)-1))]
    totals=list(map(sum,bins))
    assert [s.mass(F(1,256)) for s in shores]==totals==[1509921,7232409]
    for s,z in zip(shores,totals,strict=True):
        assert ThreeFillShore(law,s.old,t).count==z
        for level in range(11):
            lo,hi=s.mass_interval(level,Work())
            assert lo<=z<=hi and hi-lo<=4*z*F(100,201)**level
    class Tape:
        def __init__(self,p):
            self.x=p
        def getrandbits(self,n):
            value,self.x=divmod(self.x*2**n,1)
            return int(value)
    p=F(totals[0],sum(totals))
    cases=0
    deepest=0
    for order in (0,1):
        pair=shores[::-1] if order else shores
        boundary=1-p if order else p
        for k in range(1,27):
            for side in (0,1):
                x=boundary+(2*side-1)*F(1,1<<(k+3))
                work=Work()
                assert exact_shore(pair,Tape(x),work) is pair[side]
                cases+=1
                deepest=max(deepest,work.levels)
    print("dual conditional counts, normalization tests, deepest level",bins,cases,deepest)


def collision_tape(model,ground):
    """Force a mismatch of shores, then actual equality of two complete logical draws."""
    from exact_draws_by_interval_refinement_on_mixed_prism_ports import Work
    from mixed_private_gates_from_received_prism_observations import exact_shore
    n=model.law.N
    changed=next(ground^(1<<i) for i in range(n)
                 if model.law.energy(ground^(1<<i))==model.law.floor+1
                 and all((mask>>i)&1==0 for _,mask,rhs in model.fiber.logical))
    q=model.law.q
    class Tape:
        def __init__(self):
            self.operations=[]
        def randrange(self,stop):
            if stop==q.denominator+(q.numerator<<n):
                return q.denominator
            return 0
        def getrandbits(self,k):
            if k==n:
                return changed
            if k==model.ref.sites:
                return 0
            size,w=self.operations.pop(0)
            assert size==k
            return w
        def choice(self,choices):
            return choices[0]
    tape=Tape()
    class Probe:
        def __init__(self,pick):
            self.pick=pick
        def getrandbits(self,k):
            w=0 if self.pick==0 else (1<<k)-1
            self.pick=1
            tape.operations.append((k,w))
            return w
        def randrange(self,stop):
            return 0
        def choice(self,choices):
            return choices[0]
    results=[]
    for i in (0,1,0,0):
        rng=Probe(i)
        s=exact_shore(model.shores,rng,Work())
        assert s is model.shores[i]
        results.append(s.draw_exact(rng,Work()))
    assert results[0]!=results[1] and results[2]==results[3]
    work=Work()
    hot=model.draw_exact(tape,work)
    assert not tape.operations and work.hot_proposals==2 and work.collisions==1
    assert spins(model,hot)==changed
    return hot


if __name__=="__main__":
    for command in sys.argv[1:] or ("growing","bare","decorated"):
        if command=="growing":
            growing()
            thresholds()
        elif command in ("bare","decorated"):
            actual(command=="decorated")
        else:
            raise ValueError(command)
