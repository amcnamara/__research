"""Recover replica counts from signed bundle equations and both original old shores."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import prod
from random import Random
from sys import argv

import networkx as nx
import numpy as np

from a_bounded_vacancy_census_on_degree_six_measured_prisms import pack_census, physical_majority
from binary_features_in_the_measured_planar_sat_reference import ROOT_PAIR, TWIN_PAIRS
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import scramble, stream_digest
from check_cut_observables_on_disjoint_sat_name_pairs import bits, received_bundles
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from constructing_failure_cells import reduce_rows
from degree_one_calibrators_for_a_signed_prism_vacancy_census import AcquiredPositiveQueries, calibrated_ports, endpoint_arguments
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from independent_sets_in_binary_measured_planar_sat_prisms import compile_independent_sets
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber, impose
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic


class RawArguments:
    def __init__(self, reader, ref, pins):
        self.bundles=received_bundles(reader.native,ref)
        self.pins=pins
        self.owner={a:(i,1<<j) for i,(ns,_) in enumerate(self.bundles) for j,a in enumerate(ns)}

    def spin(self, probe):
        names,offset=probe
        used=defaultdict(int)
        for a in names:
            if a in self.pins:
                offset^=self.pins[a]
            else:
                i,col=self.owner[a]
                used[i]^=col
        mask=0
        for i,subset in used.items():
            if subset:
                ns,gauge=self.bundles[i]
                if subset!=(1<<len(ns))-1:
                    raise ValueError("a supposed spin read contains a partial bundle")
                mask^=1<<i
                offset^=gauge
        return mask,offset

    def physical(self, mask):
        names,offset=[],0
        for i in bits(mask):
            block,sign=self.bundles[i]
            names.extend(block)
            offset^=sign
        return tuple(names),offset


LOCAL=tuple(sorted(sum(1<<i for i in pair) for pair in (*TWIN_PAIRS,ROOT_PAIR)))
TWINS={sum(1<<i for i in pair) for pair in TWIN_PAIRS}


@cache
def local_minima(state, masks):
    cells=1<<len(masks)
    energy=[10**5]*cells
    ways=[0]*cells
    first=[None]*cells
    for w,e in enumerate(local_prices(0,state//2,state%2)):
        s=sum(((w&m).bit_count()%2)<<j for j,m in enumerate(masks))
        if e<energy[s]:
            energy[s],ways[s],first[s]=e,1,w
        elif e==energy[s]:
            ways[s]+=1
    return np.array(energy,dtype=np.int16),np.array(ways,dtype=np.int64),first


def received_shores(law):
    graph = nx.MultiGraph()
    graph.add_nodes_from(range(law.n))
    graph.add_edges_from(law.ends)
    if law.field or not nx.is_connected(graph) or set(dict(graph.degree).values()) != {3}:
        raise ValueError("expected a connected, zero-field cubic graph")
    colors = nx.bipartite.color(graph)
    first = sum(1 << v for v in graph if colors[v])
    return first, ((1 << law.n) - 1) ^ first


class ShoreEnumeration:
    """Enumerate affine feature words directly, independently of the recovered conflict graph."""
    def __init__(self, law, converter, observations):
        self.law,self.converter=law,converter
        constraints=[converter.spin(row) for row in observations]
        self.atom=[]
        for edge in range(len(law.ends)):
            start=law.n+12*edge
            self.atom.extend(m<<start for m in LOCAL if any(mask & (m<<start) for mask,_ in constraints))
        rows=[(self.feature(mask),rhs) for mask,rhs in constraints]
        base=reduce_rows(rows)
        assert base is not None
        equations=sorted((m.bit_length()-1,m,rhs) for m,rhs in base)
        fixed=impose(0,equations)
        phases=[fixed]
        pivots={p for p,_,_ in equations}
        for i in range(len(self.atom)):
            if i not in pivots:
                move=impose(1<<i,equations)^fixed
                phases.extend([v^move for v in phases])
        self.phases=phases
        self.keys=[]
        nphase=len(phases)
        twin_counts=np.zeros(nphase,dtype=np.int16)
        for e in range(len(law.ends)):
            start=law.n+12*e
            pairs=[(i,(m>>start)&4095) for i,m in enumerate(self.atom) if (m>>start)&4095]
            masks=tuple(m for _,m in pairs)
            ids=np.zeros(nphase,dtype=np.uint8)
            for j,(i,m) in enumerate(pairs):
                vals=np.fromiter(((w>>i)&1 for w in phases),dtype=np.uint8,count=nphase)
                ids|=vals<<j
                if m in TWINS:
                    twin_counts+=vals
            for uv in range(4):
                prices,_,_=local_minima(uv,masks)
                assert all(val >= -5+int(uv==3)+sum((s>>j)&1 for j,m in enumerate(masks) if m in TWINS)
                           for s,val in enumerate(prices))
            self.keys.append((masks,ids))
        assert int(twin_counts.max())==int(twin_counts.min())
        self.floor=-5*len(law.ends)-law.n//2+int(twin_counts.min())
        self.shores=received_shores(law)
        self.grounds=[]
        self.shore_counts=[]
        for shore in self.shores:
            prices=np.full(nphase,-shore.bit_count(),dtype=np.int32)
            counts=[]
            for (u,v),(masks,ids) in zip(law.ends,self.keys,strict=True):
                state=2*((shore>>u)&1)+((shore>>v)&1)
                assert state in (1,2)
                local,ways,_=local_minima(state,masks)
                prices+=local[ids]
                counts.append(ways[ids])
            assert int(prices.min())>=self.floor
            total=0
            for pos in np.flatnonzero(prices==self.floor):
                pos=int(pos)
                ways=prod(int(w[pos]) for w in counts)
                self.grounds.append((shore,pos,ways))
                total+=ways
            self.shore_counts.append(total)
        assert self.grounds

    def feature(self, mask):
        value=0
        for i,atom in enumerate(self.atom):
            if atom&mask:
                if atom&mask!=atom:
                    raise ValueError("the physical parity splits an edge feature")
                mask^=atom
                value|=1<<i
        if mask:
            raise ValueError("the physical parity is outside measured features")
        return value

    def table(self, taps):
        decoded=[(self.feature(m),b) for m,b in map(self.converter.spin,taps)]
        result=Counter()
        for _,pos,ways in self.grounds:
            w=self.phases[pos]
            result[tuple((w&m).bit_count()%2^b for m,b in decoded)]+=ways
        return result

    def word(self, record):
        shore,pos,_=record
        spin=shore
        for e,((u,v),(masks,ids)) in enumerate(zip(self.law.ends,self.keys,strict=True)):
            state=2*((shore>>u)&1)+((shore>>v)&1)
            first=local_minima(state,masks)[2][ids[pos]]
            spin|=first<<(self.law.n+12*e)
        assert self.law.energy(spin)==self.floor
        return spin


def normalized(table):
    total=sum(table.values())
    return {k:Fraction(w,total) for k,w in table.items()}


def rate(table, threshold):
    return Fraction(sum(n for pattern,n in table.items() if sum(pattern)>=threshold),sum(table.values()))


def raw_word(reader, case, pins, ref, obs, enum, rng):
    spin=enum.word(rng.choice(enum.grounds))
    fiber=NamedParityFiber(reader.native,ref,obs)
    named=fiber.lift(spin,rng)
    loss,word=reader.native.complete(named)
    assert all(word[a]==b for a,b in pins.items())
    assert all(sum(word[a] for a in group)%2==rhs for group,rhs in obs)
    expected_names={abs(name) for name in reader.native.mapping.values()}
    assert literal_loss(case.native.printed,word,expected_names)==loss
    return loss,word,spin


def shared_shore(ref, raw):
    law=ref.spins
    shores=received_shores(law)
    orientations=[(shores[0]>>u)&1 for u,_ in law.ends]
    edges=[j for j,o in enumerate(orientations) if o==orientations[0]][:2]
    masks=[5<<(law.n+12*j) for j in edges]
    probes=[raw.physical(m) for m in masks]
    assert len(set(a for ns,_ in probes for a in ns))==120
    assert list(map(raw.spin,probes))==[(m,0) for m in masks]
    table=Counter()
    for old in shores:
        u,v=law.ends[edges[0]]
        uv=2*((old>>u)&1)+((old>>v)&1)
        e,ways,_=local_minima(uv,(5,))
        p=[int(n) if cost==min(e) else 0 for cost,n in zip(e,ways,strict=True)]
        assert sum(p)==3
        for a in (0,1):
            for b in (0,1):
                table[a,b]+=p[a]*p[b]
    assert normalized(table)=={(0,0):Fraction(1,18),(0,1):Fraction(1,9),
                               (1,0):Fraction(1,9),(1,1):Fraction(13,18)}
    assert Fraction(13,18)-Fraction(5,6)**2==Fraction(1,36)
    return normalized(table)


def original(decorated):
    stars=nx.disjoint_union(nx.star_graph(6),nx.star_graph(6))
    source=compile_independent_sets(stars,0)
    rich,_=triangle_rich_cubic(source.prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=911123+int(decorated))
    pins=physical_pins(case,case.frame(0,Random(381915)))
    # The fixture already ran LastCellNativeWords on the original numbered triples.
    reader=NumberedFewFieldSAT(case.native)
    power=2*len(rich)+31
    ref=reader.condition(reader.read_pins(pins),grid_weight(COLD_CELL)**power)
    raw=RawArguments(reader,ref,pins)
    rng=Random(18908+decorated)
    digest=stream_digest(case.native.printed)
    expected=("7599d11cc81e230e015738609a7f405c18f2de09b909d5d25426bb5aba4b8868",
              "c761a79e28bc6ebe2c6e91b3fd5a500aab228b44836bc0f609ca64b7f3cdde08")
    assert digest==expected[int(decorated)]
    print("received layout, rows, digest, effective power",decorated,len(case.native.printed),digest,power,flush=True)
    print("unmeasured equal-shore two-probe law",shared_shore(ref,raw),flush=True)
    for calibration in (False,True):
        graph=nx.disjoint_union(stars,nx.path_graph(2)) if calibration else stars
        job=compile_independent_sets(graph,0)
        assert tuple(job.prism.edges())==tuple(source.prism.edges())
        obs=scramble(job.physical(case),345879)
        enum=ShoreEnumeration(ref.spins,raw,obs)
        assert len(enum.grounds)==65**2*(3 if calibration else 1)
        assert {w for _,_,w in enum.grounds}=={job.ground_factor}
        assert sorted(enum.shore_counts)==[0,job.ground_factor*len(enum.grounds)]
        loss,word,spin=raw_word(reader,case,pins,ref,obs,enum,rng)
        numbers=[]
        for marks,odds in (((0,7),64),((1,8),33)):
            if calibration:
                family=endpoint_arguments(job,case,pins,marks,(14,))
                taps=family.taps(0)
            else:
                program=pack_census(job,case,pins,marks)
                taps=program.taps(2)
                assert raw.spin(taps[-1])==(0,0) and raw.spin(program.taps(1)[-1])==(0,1)
            assert len({a for ns,_ in taps for a in ns})==180
            marg=enum.table(taps[:2])
            assert normalized(marg)=={(x,y):Fraction((odds if x else 65-odds)*(odds if y else 65-odds),4225)
                                       for x in (0,1) for y in (0,1)}
            reused=enum.table(taps[:1]*2)
            wrong=enum.table((taps[0],(taps[1][0],taps[1][1]^1)))
            assert rate(reused,2)==Fraction(odds,65) and rate(wrong,2)==Fraction(odds*(65-odds),4225)
            table=enum.table(taps)
            votes=tuple(((spin&mask).bit_count()%2)^b for mask,b in map(raw.spin,taps))
            assert physical_majority(taps,word)==int(sum(votes)>=2)
            numbers.append(rate(table,2))
            if calibration:
                p=Fraction(odds,65)
                assert numbers[-1]==p*p+2*p*(1-p)/3
                assert pins.keys().isdisjoint(a for ns,_ in taps for a in ns)
                assert sum(n for pattern,n in table.items() if pattern[-1])*3==sum(table.values())
        assert numbers==([Fraction(12416,12675),Fraction(5379,12675)] if calibration else
                         [Fraction(4096,4225),Fraction(1089,4225)])
        assert numbers[0]-numbers[1]>Fraction(1,2)+2*2**ref.spins.N*ref.spins.q
        print("real calibration edge, two shore masses, affine phases and minimizing phases, joint rates, native loss",
              calibration,tuple(enum.shore_counts),len(enum.phases),len(enum.grounds),numbers,loss,flush=True)
        if not calibration:
            positive=pack_census(job,case,pins,(0,1,2)).vacancies
            acquired=AcquiredPositiveQueries(reader,ref,obs)
            arm=acquired.read(positive)
            assert arm.isolated==(False,False,False)
            class FixedTicket:
                def __init__(self, value):
                    self.value=value
                def randrange(self, upper):
                    assert 0 <= self.value < upper
                    return self.value
            assert [arm.majority(FixedTicket(v)) for v in range(4)]==[0,1,1,1]
            assert rate(enum.table(positive),2)==Fraction(49,65)
            assert rate(enum.table(positive),2)!=Fraction(64*33**2+2*64*33*32+33**2,65**3)
            for bad,msg in ((positive[:1]*3,"distinct"),((positive[0],(positive[1][0],positive[1][1]^1),positive[2]),"polarity")):
                try:
                    acquired.read(bad)
                except ValueError as e:
                    assert msg in str(e)
                else:
                    raise AssertionError("a false raw-name promise was accepted")
            print("one correlated star, positive majority rate and graph-aware coin",Fraction(49,65),Fraction(3,4),flush=True)
    # Actual registered argument construction with one original endpoint and four real calibration edges.
    job,targets,refs=calibrated_ports(nx.path_graph(2),1,1,prism_side=len(source.prism)//2)
    family=endpoint_arguments(job,case,pins,targets,refs)
    en=ShoreEnumeration(ref.spins,raw,family.observations)
    answers=[rate(en.table(family.taps(j)),3) for j in range(5)]
    assert answers==[Fraction(v,81) for v in (25,35,46,56,64)]
    loss,word,_=raw_word(reader,case,pins,ref,family.observations,en,rng)
    print("same numbered file, four degree-one references, five signed threshold rates, named readout",
          answers,loss,[physical_majority(family.taps(j),word) for j in range(5)],flush=True)
    # Genuine nonunit control, two independent edges at activity two, on these same old cells.
    other=compile_independent_sets(nx.disjoint_union(nx.path_graph(2),nx.path_graph(2)),1,
                                   prism_side=len(source.prism)//2)
    weighted=ShoreEnumeration(ref.spins,raw,other.physical(case))
    wt=weighted.table(pack_census(other,case,pins,(0,2)).vacancies)
    assert rate(wt,2)==Fraction(9,25)!=Fraction(4,9)
    print("nonunit endpoint double vacancy; unit endpoint comparator",rate(wt,2),Fraction(4,9),flush=True)


if __name__=="__main__":
    for layout in argv[1:] or ("bare","decorated"):
        if layout not in ("bare","decorated"):
            raise ValueError(layout)
        original(layout=="decorated")
