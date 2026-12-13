"""Counts, two-use rejection and complete original lifts for a three-partition marker."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction
from itertools import product
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_two_unmeasured_names_in_a_guarded_sat_prism import sector_count, spins
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair
from seeded_exact_one_ports import solutions
from signed_prism_ports_as_general_perfect_matchings import GeneralShore, recovered_rows
from three_positive_uses_for_a_guarded_prism_marker import (
    ThreePositiveUses, default_word, literal, original_ground, three_use_marker, valid,
)
from two_unmeasured_sat_names_in_a_parsimonious_prism import (
    ComparedPrismReference, GuardedExactOne, ThreeFillShore, guarded_exact_one,
)


def controls():
    total = 0
    for n,cnf,padding in ((0,(),0),(0,((),),0),(0,(),1),(0,((),),1),
                          (1,((1,-1),),1),(1,((1,),(-1,)),1)):
        s = three_use_marker(n,cnf,padding)
        expected = Counter({x:1<<s.m for x in range(1<<s.old.variables) if valid(s.old,x)})
        observed = Counter()
        full = set()
        for ones in solutions(s.circuit.clauses):
            w = sum(1<<(i-1) for i in ones)
            assert w not in full
            full.add(w)
            old = s.decode(w)
            assert literal(w,s.circuit.marker)==literal(old,s.old.marker)
            observed[old] += 1
        assert observed == expected
        for old in expected:
            for j in range(1<<s.m):
                full.remove(s.lift(old,j))
        assert not full and default_word(s.old) in observed
        print("old signed clauses, expanded rows, three-use variables, masses",
              s.old.clauses,s.m,s.circuit.variables,sorted(observed.items()),flush=True)
        total += observed.total()
    rng = Random(90234)
    for _ in range(100):
        cnf = tuple(tuple(rng.choice((-2,-1,1,2)) for _ in range(3)) for _ in range(5))
        s = three_use_marker(2,cnf,2)
        w = default_word(s.old)
        assert s.decode(s.lift(w,rng.getrandbits(s.m)))==w
        assert literal(w,s.old.marker)==0
    print("exhaustive lifted words",total,"and 100 larger default checks",flush=True)


def padded():
    """Independently eliminate original three-way edge words on a larger projected control."""
    for j,cnf in enumerate((((1,-1),),((1,),(-1,)))):
        s = three_use_marker(1,cnf,1)
        job = s.prism()
        law = SimpleNamespace(ends=list(job.prism.edges()),n=len(job.prism))
        shore = sum(y<<x for x,y in nx.bipartite.color(job.prism).items())
        olds = (shore,shore^((1<<law.n)-1))
        logical = [(i,(1<<x)^(1<<y),t) for i,(x,y,t) in enumerate(job.checks)]
        fibers = [ThreeFillShore(law,a,logical) for a in olds]
        model = SimpleNamespace(law=law,fiber=SimpleNamespace(logical=logical),
                                minima=SimpleNamespace(shores=fibers))
        assert check_general(model)==[81] and not fibers[1].count
        totals = []
        site,offset = job.probe
        for bit in (0,1):
            more = logical+[(len(logical),1<<site,offset^bit)]
            totals.append(ThreeFillShore(law,shore,more).count)
        assert totals == [v*job.ground_factor for v in (512,2048*(1-j))]
        assert sum(totals)==fibers[0].count
        for old in range(1<<s.old.variables):
            if valid(s.old,old):
                for t in (0,(1<<s.m)-1):
                    word = s.lift(old,t)
                    for k in (0,job.ground_factor-1):
                        g = original_ground(job,word,k)
                        assert g.bit_count()==8*len(job.prism)
                        assert ((g>>site)&1)^offset == literal(old,s.old.marker)
        print("padded",j,"width",fibers[0].width,"conditional counts",totals,flush=True)


def check_general(model):
    counts = []
    for shore in model.minima.shores:
        if not shore.count:
            try:
                GeneralShore(model.law,shore.old,model.fiber.logical)
            except EmptyShore:
                continue
            raise AssertionError("other shore survived")
        rows,roots,parity = recovered_rows(model.law,shore.old,model.fiber.logical)
        uses = Counter(r for table in rows if len(table.roots)>1 for r in table.roots)
        assert not parity and set(uses)==roots and set(uses.values())=={3}
        assert all(len(t.roots)==3 for t in rows if len(t.roots)>1)
        try:
            GeneralShore(model.law,shore.old,model.fiber.logical)
        except ValueError as exc:
            assert "more than two nonunary incidences" in str(exc)
        else:
            raise AssertionError("signed two-use matcher accepted the third service")
        counts.append(len(uses))
    return counts


def folded(no):
    # For x OR NOT x the only relation left is E(a,x,s) with a=1-marker.
    # For x AND NOT x the unique default is E(a,s,s) with x=s=0.
    old = guarded_exact_one(1,((1,),(-1,)) if no else ((1,-1),),0)
    row = (1,2,2) if no else (1,2,3)
    compact = GuardedExactOne(max(row),(row,),1)
    projected = set()
    for w in range(1<<compact.variables):
        if valid(compact,w):
            a,x,s = (literal(w,i) for i in row)
            projected.add(x | ((1-a)<<1) | (s<<3) | ((a if not no else 0)<<4))
    assert projected == {w for w in range(1<<old.variables) if valid(old,w)}
    return ThreePositiveUses.positive(compact)


def physical(decorated):
    compilers = [folded(i) for i in (0,1)]
    jobs = [s.prism() for s in compilers]
    assert jobs[0].probe==jobs[1].probe
    rich,_ = triangle_rich_cubic(jobs[0].prism)
    n = len(rich)
    R = 2*n+31
    case = independent_set_print(rich,decorated,repeats=1,seed=21022+decorated)
    print("printed",decorated,n,R,len(case.native.printed),flush=True)
    # The producer has already parsed the complete literal stream via LastCellNativeWords.
    reader = NumberedCyclicSAT(case.native)
    pins = physical_pins(case,case.frame(0,Random(48381)))
    weight = grid_weight(COLD_CELL)**R
    assert (1<<n)*weight < Fraction(1,1<<100)
    probes = []
    for index,(s,job) in enumerate(zip(compilers,jobs,strict=True)):
        address,offset = job.probe
        obs,probe = replace(job,probe=(address,offset^1)).physical(case)
        probes.append(probe)
        t = 2 + 4*s.circuit.variables
        assert len(obs)==30*t+14 and len({v for pair,_ in obs for v in pair})==2*len(obs)
        assert not set(probe).intersection(pins) and all(set(probe).isdisjoint(a) for a,_ in obs)
        model = ComparedPrismReference(reader,pins,obs,weight=weight)
        assert check_general(model)==[s.circuit.variables]
        exponent = 29*(n-t)-14
        assert len(model.fiber.logical)==t and model.fiber.lift_count==1<<exponent
        assert len(model.fiber.lanes)==29*t+14
        totals = [sector_count(model,NamedParityFiber(reader.native,model.ref,obs+((probe,b),)))
                  for b in (0,1)]
        base = (1<<s.m)*job.ground_factor
        assert totals == [base,base*(1-index)*2] and model.g == sum(totals)
        for a,b in product((0,1),repeat=2):
            pair = (((probe[0],),a),((probe[1],),b))
            fixed = NamedParityFiber(reader.native,model.ref,obs+pair)
            assert 2*fixed.lift_count==model.fiber.lift_count
            assert sector_count(model,fixed)==totals[a^b]
        print("observed",index,probe,t,exponent,totals,model.floor,
              "widths",[s.width for s in model.minima.shores],flush=True)
        # Construct the promised original default directly before looking at a sample.
        default_input = 1
        initial = s.lift(default_input,0)
        g = original_ground(job,initial)
        affine = model.ref.fixed_word
        for i in range(n):
            if ((g>>i)&1)^case.offsets[i]:
                m = case.masks[i]
                affine ^= m & -m
        baseline = spins(model,affine)
        assert model.law.energy(baseline)==model.floor
        default = model.fiber.lift(baseline, Random(4739))
        assert case.logical(default)==g
        physical_default = original_bits(reader,default)
        assert physical_default[probe[0]]==physical_default[probe[1]]
        assert all(physical_default[x]^physical_default[y]==q for (x,y),q in obs)
        rng = Random(50919)
        repair = MeasuredNativeRepair(reader,pins,obs)
        wanted = {0} if index else {0,1}
        for trial in range(1,31):
            named = model.draw(rng)
            physical_word = original_bits(reader,named)
            bit = physical_word[probe[0]] ^ physical_word[probe[1]]
            if bit not in wanted:
                continue
            assert model.law.energy(spins(model,named)) == model.floor
            vals = [(sum(physical_word[v] for v in sites)+off)%2 for sites,off in job.decoder(case)]
            recovered = s.decode(sum(x << i for i,x in enumerate(vals)))
            assert literal(recovered,s.old.marker)^1==bit
            if not bit:
                assert recovered==default_input
            bill = []
            for value in (named,repair.repair(named).word):
                cost,word = reader.native.complete(value)
                assert all(word[v]==q for v,q in pins.items())
                assert all(word[a]^word[b]==q for (a,b),q in obs)
                assert word[probe[0]] ^ word[probe[1]] == bit
                assert literal_loss(reader.native.printed,word,set(word))==cost
                a,b,c = repair.prices.prices(value).actual
                assert cost == a+b+c
                bill.append((cost,R*(a+b)+c))
                del word
            P = (7*R+6)*n//2
            assert 16*bill[1][1] < 45*P
            print("word",index,bit,"trial",trial,"base and repeated prices",bill,"P",P,flush=True)
            wanted.remove(bit)
            if not wanted:
                break
        assert not wanted
        del repair,model
    assert probes[0]==probes[1]


if __name__=="__main__":
    controls()
    padded()
    for decoration in (False,True):
        physical(decoration)
