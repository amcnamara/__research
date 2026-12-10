"""Independent literal lift counts, ground Fourier counts and named-word prices on two prism prints."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import cache
from random import Random

import networkx as nx

from cut_characters_of_disjoint_named_sat_measurements import PairedBundles, parity, two_crossings
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_independent_sets_at_the_unmeasured_sat_prism_floor import score_pair
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from disjoint_name_pairs_at_the_original_planar_sat_floor import compile_disjoint_ports
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from paired_spin_observations_at_the_original_sat_prism_floor import OriginalFloorReference
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def tiny():
    rng = Random(560)
    names = (17,29,41,43,53,61,101,127)
    bundles = tuple((names[i:i+2],(i//2)%2) for i in range(0,8,2))
    def pairings(raw):
        return tuple((tuple(names[j] for j in inds),int(i==0)) for i,inds in enumerate(raw))
    cycle = pairings(((0,2),(3,4),(5,6),(7,1)))
    parallel = pairings(((0,2),(1,3),(4,6),(5,7)))
    layouts = [cycle,parallel,cycle[:-1],parallel[:-1],pairings(((0,1),(2,3),(4,6),(5,7))),
               pairings(((0,),(2,),(4,),(6,))),pairings(((0,),(1,),(2,3),(4,6)))]
    for _ in range(24):
        ids=list(range(8))
        rng.shuffle(ids)
        groups=[]
        while ids:
            k=min(len(ids),rng.randrange(1,3))
            if rng.randrange(4):
                groups.append(ids[:k])
            del ids[:k]
        layouts.append(pairings(groups))
    tests=0
    contrasted=0
    for h,obs in enumerate(layouts):
        system=PairedBundles(bundles,obs)
        sections=defaultdict(list)
        for word in range(256):
            def val(a):
                return (word>>names.index(a))&1
            if any(parity(val(a) for a in ns)!=b for ns,b in obs):
                continue
            spin=sum((parity(val(a) for a in ns)^b)<<i for i,(ns,b) in enumerate(bundles))
            sections[spin].append(word)
        if h<4:
            assert len(system.checks)==(1,2,0,1)[h]
            assert bool(sections.get(0))==(h in (2,3))
        for spin in range(16):
            section=system.section(spin)
            assert (section is not None)==bool(sections[spin])==all(
                (spin&row).bit_count()%2==b for row,b in system.checks)
            if section is None:
                continue
            assert len(sections[spin])==1<<system.dimension
            sample=system.lift(section,rng)
            assert sum(sample[v]<<j for j,v in enumerate(names)) in sections[spin]
            for mask in range(256):
                ns=tuple(a for j,a in enumerate(names) if mask>>j&1)
                ones=sum((mask&w).bit_count()%2 for w in sections[spin])
                prediction=system.character(section,ns)
                assert (2*ones==len(sections[spin])) if prediction is None else (ones==prediction*len(sections[spin]))
                tests+=1
        probes=system.cut_tree_probes()
        for left,left_words in sections.items():
            if not left_words:
                continue
            for right,right_words in sections.items():
                if right<=left or not right_words:
                    continue
                found=next((ns,mask,offset) for ns,mask,offset in probes if ((left^right)&mask).bit_count()%2)
                ns,mask,offset=found
                exhaustive=min(parity(row for i,row in enumerate(system.rows) if other>>i&1).bit_count()
                               for other in range(16) if ((left^right)&other).bit_count()%2)
                assert len(ns)==exhaustive
                raw_mask=sum(1<<names.index(a) for a in ns)
                for state,pool in ((left,left_words),(right,right_words)):
                    assert all(((raw_mask&w).bit_count()%2)^offset==(mask&state).bit_count()%2 for w in pool)
                contrasted+=1
    print("small signed layouts, literal raw assignments, exact conditional parity laws",len(layouts),256*len(layouts),tests,"cut-tree contrasts",contrasted,flush=True)


def bits(mask):
    while mask:
        low=mask & -mask
        yield low.bit_length()-1
        mask^=low


def received_bundles(native,ref):
    signed=[native.mapping[v] for v in native.sites]
    result=[]
    for v in ref.nodes:
        sites=[signed[j] for j in bits(ref.bundles[v])]
        result.append((tuple(abs(a) for a in sites),ref.gauge[v]^parity(1^int(a<0) for a in sites)))
    return tuple(result)


@cache
def local_character(a,b,mask):
    costs=local_prices(0,a,b)
    least=min(costs)
    return sum((-1)**((mask&word).bit_count()%2) for word,cost in enumerate(costs) if cost==least)


def transform(law):
    @cache
    def evaluate(mask):
        total=0
        for shore in (law.shore,law.shore^((1<<law.n)-1)):
            product=(-1)**((mask&shore).bit_count()%2)
            for j,(u,v) in enumerate(law.ends):
                a,b=(shore>>u)&1,(shore>>v)&1
                assert a!=b
                product*=local_character(a,b,(mask>>(law.n+12*j))&4095)
                if not product:
                    break
            total+=product
        return total
    def count(checks):
        terms=[(0,0)]
        for row,b in checks:
            terms.extend([(mask^row,rhs^b) for mask,rhs in terms])
        numerator=sum((-1)**rhs*evaluate(mask) for mask,rhs in terms)
        q,r=divmod(numerator,len(terms))
        assert r==0
        return q
    return count


def opposite_tap_sections(model, original, alternative, probes, taps, obs, rewired, rng):
    idx,offset=taps[0]
    first=model.ground_logical(rng)
    for _ in range(1024):
        other=model.ground_logical(rng)
        if (first^other)>>idx&1:
            break
    else:
        raise AssertionError("missing the opposite positive-mass tap")
    assert model.law.energy(first)==model.law.energy(other)==model.floor
    pending=sorted(original.bundles[idx][0])
    history=[]
    reference=original.lift(original.section(first),rng)
    while len(pending)>1:
        # The next site really depends on the preceding answer.
        j=0 if not history or history[-1][1] else -1
        a=pending.pop(j)
        history.append((a,reference[a]))
    last,=pending
    signatures=[]
    for spin in (first,other):
        limited=original.section(spin,history)
        assert limited is not None and len(limited)==len(original.section(spin))+29
        raw=original.lift(limited,rng)
        assert all(raw[a]==v for a,v in history)
        assert all(parity(raw[a] for a in ns)==v for ns,v in obs)
        signatures.append(raw[last])
        side=probes[idx]
        pairs=set()
        for mask in range(4):
            candidate=alternative.section(spin,tuple((a,(mask>>j)&1) for j,a in enumerate(side)))
            if candidate is None:
                continue
            assert len(candidate)==len(alternative.section(spin))+1
            physical=alternative.lift(candidate,rng)
            assert all(parity(physical[a] for a in ns)==v for ns,v in rewired)
            assert (parity(physical[a] for a in side)^offset)==(((spin>>idx)&1)^original.bundles[idx][1]^offset)
            pairs.add(mask)
        assert pairs in ({0,3},{1,2})
    assert signatures[0]^signatures[1]==1
    pins=tuple(((a,),value) for a,value in history)
    unary=PairedBundles(original.bundles,pins)
    assert unary.checks==()
    for h,spin in enumerate((first,other)):
        assert unary.character(unary.section(spin),(last,))==signatures[h]
    all_pinned=PairedBundles(original.bundles,pins+(((last,),signatures[0]),))
    assert len(all_pinned.checks)==1 and all_pinned.dimension==unary.dimension
    assert all_pinned.section(first) is not None and all_pinned.section(other) is None


def test_received(decorated, *, transcripts_only=False):
    jobs=[compile_disjoint_ports(g,6) for g in (nx.star_graph(3),nx.path_graph(4))]
    rich,_=triangle_rich_cubic(jobs[0].prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    reader=NumberedCyclicSAT(case.native.printed)
    pins=physical_pins(case,case.frame(0,Random(64571)))
    R=2*len(rich)+31
    weight=grid_weight(COLD_CELL)**R
    for j,job in enumerate(jobs):
        obs=job.physical(case)
        model=OriginalFloorReference(reader,pins,obs,weight=weight)
        bundles=received_bundles(reader.native,model.ref)
        original=PairedBundles(bundles,obs)
        rewired,probes=two_crossings(original,obs)
        alternative=PairedBundles(bundles,rewired)
        assert original.checks==alternative.checks and len(original.checks)==12
        assert original.dimension==alternative.dimension==6264 and len(original.rows)==228
        assert original.columns==alternative.columns==30*228-360
        assert all(row.bit_count()==30 for row in original.rows)
        assert {name for pair,_ in obs for name in pair}=={name for pair,_ in rewired for name in pair}
        count=transform(model.law)
        g=count(original.checks)
        assert count(())==model.law.g==774840978 and g==model.g==(314928,279936)[j]
        coord={frozenset(ns):i for i,(ns,_) in enumerate(bundles)}
        taps=[(coord[frozenset(ns)],rhs) for ns,rhs in job.decoder(case)]
        minority=[]
        for idx,offset in taps:
            shift=bundles[idx][1]^offset
            ways=count(original.checks+((1<<idx,1^shift),))
            minority.append(Fraction(ways,g))
            assert alternative.rows[idx].bit_count()==len(probes[idx])==2
            assert original.rows[idx].bit_count()==30
        assert minority==([Fraction(1,9)]+[Fraction(4,9)]*3 if not j else
                          [Fraction(3,8),Fraction(1,4),Fraction(1,4),Fraction(3,8)])
        assert Fraction(2**228, g)*model.law.q < Fraction(1,2**100)
        rng=Random(3207+13*j+decorated)
        spin=model.ground_logical(rng)
        assert model.law.energy(spin)==model.floor==model.law.floor==-96
        opposite_tap_sections(model,original,alternative,probes,taps,obs,rewired,Random(2801+decorated+j))
        section=alternative.section(spin)
        raw=alternative.lift(section,rng)
        for idx,offset in taps:
            names=probes[idx]
            assert all(alternative.character(section,(v,)) is None for v in names)
            assert alternative.character(section,names)==parity(raw[v] for v in names)
            assert parity(raw[v] for v in names)^offset == ((spin>>idx)&1)^bundles[idx][1]^offset
        combined=pins|raw
        assert len(combined)==len(reader.native.sites)
        named=sum((1^int(reader.native.mapping[v]<0)^combined[abs(reader.native.mapping[v])])<<k
                  for k,v in enumerate(reader.native.sites))
        if transcripts_only:
            print('opposite acquired ground words, common adaptive history, resolving pair', decorated, j, g, 29, 2, flush=True)
            continue
        repair=MeasuredNativeRepair(reader,pins,rewired)
        assert repair.rank==348
        fixed=repair.repair(named).word
        words,P,rows,scores=score_pair(reader,case,pins,rewired,R,(named,fixed),repair)
        assert words[0].items() >= combined.items() and 16*scores[1]<45*P
        assert all(all((parity(w[v] for v in ns)^offset)==(parity(w[v] for v in probes[coord[frozenset(ns)]])^offset)
                       for ns,offset in job.decoder(case)) for w in words)
        print("decoration, graph, floor, measured count, exact marginal vector, minimum informative reads before/after, "
              "P, numbered clauses per word, sampled ground and direct repair costs",
              decorated,tuple(job.graph.edges()),model.floor,g,minority,(30,2),P,rows,scores,flush=True)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--transcripts-only", action="store_true", help="skip the full repeated-clause pricing")
    args=parser.parse_args()
    tiny()
    for d in (False,True):
        test_received(d,transcripts_only=args.transcripts_only)
