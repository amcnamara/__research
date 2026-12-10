"""Check the conditional law on two unobserved raw names against a guarded SAT/UNSAT pair."""

from fractions import Fraction
from itertools import product
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from two_unmeasured_sat_names_in_a_parsimonious_prism import (
    ComparedPrismReference, GuardedExactOne, ThreeFillShore, compile_exact_one_prism,
    compile_guarded_prism, guarded_exact_one,
)


def exact_word(word,clauses):
    return all(sum(((word>>(abs(lit)-1))&1)^(lit<0) for lit in row)==1 for row in clauses)


def semantic_controls():
    for a,b in product((0,1),repeat=2):
        complete=[(c,p,q,r) for c,p,q,r in product((0,1),repeat=4)
                  if p+q+a==1 and r+c+1-a==1 and q+c+1-b==1]
        assert len(complete)==1 and complete[0][0]==a*b
    cases=[(0,(),2),(0,((),),2),(1,((1,-1),),1),(1,((1,),(-1,)),1),
           (2,((1,2),(-1,)),1),(2,((1,2),(-1,2)),0)]
    for n,cnf,h in cases:
        semantic=guarded_exact_one(n,cnf,h)
        num=sum(all(any((((x>>(abs(lit)-1))&1)^(lit<0)) for lit in row) for row in cnf)
                for x in range(1<<n))
        counts=[0,0]
        for x in range(1<<semantic.variables):
            if exact_word(x,semantic.clauses):
                counts[(x>>(semantic.marker-1))&1]+=1
        assert counts==[1,(1<<h)*num]
    activity=31
    one_path=1+3*activity+activity**2
    joined=tuple(Fraction(16*one_path**2,32*one_path**2+32**(2*target)-1) for target in (2,3))
    assert joined==(Fraction(712336,1466615),Fraction(17808400,1109358623))
    print("four unique AND extensions, six full exact-one networks, five-copy path competitor",joined,flush=True)


def spins(model,named):
    ref=model.ref
    return sum((((named&ref.bundles[v]).bit_count()%2)^ref.gauge[v])<<i for i,v in enumerate(ref.nodes))


def sector_count(model,fiber):
    law=model.law
    return sum(ThreeFillShore(law,shore,fiber.logical).count
               for shore in (law.shore,law.shore^((1<<law.n)-1)))


def literal_gate(decorated):
    circuit=GuardedExactOne(6,((4,5,1),(6,3,-1),(5,3,-2)),3)
    job=compile_exact_one_prism(circuit,6)
    rich,_=triangle_rich_cubic(job.prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    reader=NumberedCyclicSAT(case.native.printed)
    pins=physical_pins(case,case.frame(0,Random(64571)))
    obs,probe=job.physical(case)
    model=ComparedPrismReference(reader,pins,obs,weight=grid_weight(COLD_CELL)**(2*len(rich)+31))
    taps=job.decoder(case)[:2]
    totals=[]
    for a,b,c in product((0,1),repeat=3):
        more=tuple((sites,offset^v) for (sites,offset),v in zip(taps,(a,b),strict=True))
        fiber=NamedParityFiber(reader.native,model.ref,obs+more+((probe,c),))
        totals.append(sector_count(model,fiber))
    assert totals==[1728,0,1728,0,1728,0,0,1728] and model.g==sum(totals)
    price,word=reader.native.complete(model.draw(Random(331)))
    assert literal_loss(case.native.printed,word,set(word))==price
    abc=[(sum(word[v] for v in s)+o)%2 for s,o in (*taps,(probe,0))]
    assert abc[0]*abc[1]==abc[2] and all(word[u]^word[v]==rhs for (u,v),rhs in obs)
    print("layout, eight acquired raw AND sector masses, two unnamed addresses and sampled valuation",
          decorated,totals,probe,abc,price,flush=True)


def static_comparison(decorated):
    jobs=[compile_guarded_prism(1,cnf,1,8) for cnf in (((1,-1),),((1,),(-1,)))]
    rich,_=triangle_rich_cubic(jobs[0].prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    reader=NumberedCyclicSAT(case.native.printed)
    pins=physical_pins(case,case.frame(0,Random(64571)))
    answers=[]
    for job in jobs:
        obs,probe=job.physical(case)
        repair=MeasuredNativeRepair(reader,pins,obs)
        named=repair.repair().word
        base,word=reader.native.complete(named)
        assert all(word[v]==b for v,b in pins.items())
        assert all(word[a]^word[b]==rhs for (a,b),rhs in obs)
        assert literal_loss(case.native.printed,word,set(word))==base
        a,b,c=repair.prices.prices(named).actual
        assert base==a+b+c
        answers.append((word[probe[0]]^word[probe[1]],base,(2*len(rich)+31)*(a+b)+c))
    print("layout, input-only native candidate, raw XOR, literal short loss and registered bank loss",decorated,answers,flush=True)


def received(decorated):
    jobs=[compile_guarded_prism(1,cnf,1,8) for cnf in (((1,-1),),((1,),(-1,)))]
    rich,_=triangle_rich_cubic(jobs[0].prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    reader=NumberedCyclicSAT(case.native.printed)
    pins=physical_pins(case,case.frame(0,Random(64571)))
    R=2*len(rich)+31
    weight=grid_weight(COLD_CELL)**R
    settings=[j.physical(case) for j in jobs]
    first,second=settings[0][0],settings[1][0]
    assert settings[0][1]==settings[1][1]
    assert [s for s,_ in first]==[s for s,_ in second]
    (changed,)=tuple(s for (s,b),(_,c) in zip(first,second,strict=True) if b!=c)
    previous=None
    for j,(job,(obs,probe)) in enumerate(zip(jobs,settings,strict=True)):
        assert len(obs)==644 and len({v for s,_ in obs for v in s})==1288
        assert not set(probe).intersection(pins) and all(set(probe).isdisjoint(s) for s,_ in obs)
        model=ComparedPrismReference(reader,pins,obs,weight=weight)
        assert model.floor==model.law.floor==-128 and len(model.fiber.logical)==21
        assert len(model.fiber.lanes)==623 and model.fiber.lift_count==1<<8193
        counts=[sector_count(model,NamedParityFiber(reader.native,model.ref,obs+((probe,b),))) for b in (0,1)]
        assert counts==[93312,0 if j else 373248] and sum(counts)==model.g
        joint=[]
        for a,b in product((0,1),repeat=2):
            fixed=obs+(((probe[0],),a),((probe[1],),b))
            fiber=NamedParityFiber(reader.native,model.ref,fixed)
            assert 2*fiber.lift_count==model.fiber.lift_count
            joint.append(Fraction(sector_count(model,fiber),2*model.g))
        assert joint==[Fraction(counts[a^b],2*model.g) for a,b in product((0,1),repeat=2)]
        repair=MeasuredNativeRepair(reader,pins,obs)
        rng=Random(73191+decorated)
        # Keep the first diagnostic example of the dominant flag value in at most twelve fixed draws.
        for trial in range(1,13):
            named=model.draw(rng)
            physical=original_bits(reader,named)
            flag=physical[probe[0]]^physical[probe[1]]
            if flag==1-j:
                break
        assert flag==1-j and model.law.energy(spins(model,named))==model.floor
        values=[(sum(physical[v] for v in names)+offset)%2 for names,offset in job.decoder(case)]
        assert exact_word(sum(x<<i for i,x in enumerate(values)),job.circuit.clauses)
        assert flag==values[job.circuit.marker-1]
        free=((1<<model.ref.sites)-1)^model.ref.pinned
        complement=original_bits(reader,named^free)
        assert spins(model,named^free)==spins(model,named)
        assert all(complement[u]^complement[v]==b for (u,v),b in obs)
        assert all(complement[v]!=physical[v] for v in probe)
        words,P,rows,scores=score_pair(reader,case,pins,obs,R,(named,repair.repair(named).word),repair)
        assert all((w[probe[0]]^w[probe[1]])==flag for w in words) and 16*scores[1]<45*P
        print("layout, SAT flag, unobserved names, two true sector counts, joint ground law,"
              " named lift exponent, shore widths, draw number, registered P/rows/native and repair",
              decorated,1-j,probe,counts,joint,8193,[s.width for s in model.minima.shores],trial,P,rows,scores,
              flush=True)
        if j==0:
            previous=named
        else:
            # Turning on the opposite sign in its sole changed equation leaves the two readout names intact.
            positions={abs(reader.native.mapping[v]):i for i,v in enumerate(reader.native.sites)}
            candidates=[previous^(1<<positions[v]) for v in changed]
            gap,hot=min((model.law.energy(spins(model,w))-model.floor,w) for w in candidates)
            assert gap>0
            words,_,_,extra=score_pair(reader,case,pins,obs,R,(hot,repair.repair().word),repair)
            assert words[0][probe[0]]^words[0][probe[1]] and 16*extra[1]<45*P
            print("layout, explicit positive-weight UNSAT word reading one, energy gap, cost,"
                  " native-only feasible repair cost and raw readout",decorated,gap,extra,
                  words[1][probe[0]]^words[1][probe[1]],flush=True)


if __name__=="__main__":
    semantic_controls()
    for decorated in (False,True):
        literal_gate(decorated)
        received(decorated)
        static_comparison(decorated)
