"""Recover a hidden high-activity hub on one signed support and price both physical sectors."""

from dataclasses import replace
from fractions import Fraction
from random import Random
from types import SimpleNamespace
import sys
import gc

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import scramble, stream_digest
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from conditioning_on_exceptional_vertices_in_numbered_prism_laws import (
    ExceptionalHardCore, draw_numbered_with_exceptions, exception_reference,
)
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from independent_sets_in_binary_measured_planar_sat_prisms import compile_independent_sets,read_vertices
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from reading_independent_set_laws_from_numbered_prism_measurements import (
    PrismConflictLaw,UnitHardCore,
)


def cone(cells):
    graph = nx.disjoint_union_all([nx.complete_graph(6) for _ in range(cells)])
    hub = len(graph)
    graph.add_edges_from((v,hub) for v in range(hub))
    return compile_independent_sets(graph,0)


def tune_compensators(job, fields):
    """Flip the indicated root-only compensators of each designated edge head at the source."""
    edges = sorted(tuple(sorted(edge)) for edge in job.graph.edges)
    indexed = {feature:i for i,feature in enumerate(job.features)}
    toggle = set()
    for head,number in fields.items():
        slots = [j for j,(_,v) in enumerate(edges) if v==head]
        assert 0<=number<=len(slots)
        for j in slots[:number]:
            first=len(job.prism)+12*(3+3*j)
            toggle.add(indexed[first+2,first+7])
    return replace(job,checks=tuple((s,b^(sum(i in toggle for i in s)%2)) for s,b in job.checks))


def logical_model(job, seed):
    ends=tuple(job.prism.edges())
    h=len(job.prism)
    columns,target=[0]*(h+12*len(ends)),0
    for k,(s,b) in enumerate(scramble(job.checks,seed)):
        for f in s:
            for v in job.features[f]:
                columns[v]^=1<<k
        target|=b<<k
    return PrismConflictLaw(SimpleNamespace(n=h,field=0,ends=ends),columns,target)


def verify_weights(model, sampled, cells, level):
    assert min(d for _,d in model.graph.degree)>=6 and len(sampled.exceptions)==1
    found,=sampled.exceptions
    assert sorted(model.activity)==[1]*(6*cells)+[4**level]
    if level or cells>1:
        assert model.graph.degree[found]==6*cells and model.activity[found]==4**level
    tol=Fraction(1,2**18*model.size)
    measured=sampled.weights(tol)
    assert [s.chosen for s in sampled.sectors] == [frozenset(),frozenset({found})]
    exact=(7**cells,4**level)
    for current,wanted in zip(measured,exact,strict=True):
        assert abs(current/wanted-1)<Fraction(1,2**15)
    observed=measured[1]/sum(measured)
    target=Fraction(exact[1],sum(exact))
    assert abs(observed-target)<Fraction(1,2**16)
    # Keep the inferred deletion and every residual valuation on the received graph.
    # Removing only the measured activity gives the competing all-unit hub law.
    flat = tuple(w/s.factor for w,s in zip(measured,sampled.sectors,strict=True))
    flat_probability = flat[1]/sum(flat)
    exact_flat = Fraction(1, 7**cells+1)
    assert abs(flat_probability-exact_flat) < Fraction(1,2**16)
    if target-exact_flat > Fraction(1,2):
        assert observed-flat_probability > Fraction(1,2) + Fraction(1,1000)
    return found,target


def typed(cells):
    base=cone(cells)
    level=0
    while 4**level < 7**cells:
        level+=1
    for n in (0,level):
        job=tune_compensators(base,{6*cells:n})
        model=logical_model(job,180367)
        chosen=ExceptionalHardCore(model.graph,model.activity,limit=1)
        found,prob=verify_weights(model,chosen,cells,n)
        assert model.constant*2**n==base.ground_factor
        rng=Random(785794)
        present=[]
        for _ in range(16):
            group=chosen.draw(rng,Fraction(1,2**18*model.size))
            logical=model.fill(group,rng)
            x={i for i,(f,b) in enumerate(job.decoding) if (sum((logical>>v)&1 for v in job.features[f])%2)^b}
            assert (found in group)==(6*cells in x)
            assert all(u not in x or v not in x for u,v in job.graph.edges)
            assert all(sum((logical>>v)&1 for f in row for v in job.features[f])%2==b for row,b in job.checks)
            present.append(6*cells in x)
        print("typed source/compensator flips, recovered hub, sector weights, true hub probability,",
              "16 observed, pricing",cells,n,found,7**cells,4**n,prob,sum(present),dict(chosen.stats),flush=True)


def non_greedy():
    graph=nx.Graph()
    graph.add_edges_from((0,i) for i in range(2,8))
    graph.add_edges_from((1,i) for i in (2,8,9,10,11,12))
    model=ExceptionalHardCore(graph,(1,)*13,limit=1)
    assert model.exceptions==(2,) and graph.degree[2]==2 and model.stats["branch nodes"]>2
    weights=model.weights(Fraction(1,2**24))
    assert all(abs(x/y-1)<Fraction(1,2**17) for x,y in zip(weights,(1089,1024),strict=True))
    print("non-greedy low-degree deletion, exact two sector weights, branch nodes",model.exceptions,
          (1089,1024),model.stats["branch nodes"],flush=True)

def checked_hub_scores(decorated, matrix):
    expected = (((14961,15146,14894), (15158,15108,15104), (15277,15009,15070)),
                ((15345,15219,15189), (15376,15268,15200), (15425,15243,15459)))[decorated]
    assert matrix == expected
    cutoff = Fraction(45*5434,16)
    passing = sum(price < cutoff for row in matrix for price in row)
    assert passing == (5 if decorated else 9)
    return passing


def raw(cells,decorated, *, public_change=False):
    base=cone(cells)
    hub=6*cells
    levels=[0,1,2] if cells==1 else [0,3]
    jobs=[tune_compensators(base,{hub:n}) for n in levels]
    rich,_=triangle_rich_cubic(base.prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=701329+int(decorated))
    rows=case.native.printed
    pins=physical_pins(case,case.frame(0,Random(710329)))
    observations=[job.physical(case) for job in jobs]
    decoder=base.decoder(case)
    assert all([s for s,b in o]==[s for s,b in observations[0]] for o in observations)
    assert all(observations[0]!=o for o in observations[1:])
    del case
    gc.collect()
    weight=grid_weight(COLD_CELL)**(2*len(rich)+31)
    digest=stream_digest(rows)
    if cells == 1:
        assert digest == ("e17d2cbd6c43af3f94cbadf609baddfc1892e01ad84f7a7f6e8bdba82db19553",
                          "8964522b475b54003d95ebe6e9a9fe6ea8d295e64e4b685f3f6b66e2baf995e6")[decorated]
    def score_word(price, word, obs, live):
        assert literal_loss(rows,word,set(word))==price
        assert all(word[v]==bit for v,bit in pins.items())
        assert all(sum(word[v] for v in names)%2==bit for names,bit in live+obs)
        selected=read_vertices(decoder,word)
        assert not any(u in selected and v in selected for u,v in base.graph.edges)
        return selected

    if public_change:
        obs = observations[-1]
        live = scramble(obs,702317)
        price,word = draw_numbered_with_exceptions(rows,pins,live,Random(514577+levels[-1]),
                                                    Fraction(1,4096),limit=1,weight=weight)
        old = score_word(price,word,obs,live)
        if cells == 1:
            assert (price,len(word)) == ((15277,1735955),(15425,2225015))[decorated]
            assert old == {6}
        print("public changed hub, layout, clauses/hash, price, named map size, original occupation",
              decorated,len(rows),digest,price,len(word),sorted(old),flush=True)
        return
    reader=NumberedFewFieldSAT(rows)
    outputs=[]
    for level,obs in zip(levels,observations,strict=True):
        live=scramble(obs,702317)
        blind=exception_reference(reader,pins,live,weight=weight,limit=1)
        m,sector=blind.model,blind.hard_core
        found,p=verify_weights(m,sector,cells,level)
        assert m.constant*2**level==base.ground_factor
        try:
            UnitHardCore(m.graph,m.activity)
        except ValueError as err:
            assert "degree-five" in str(err)
        else:
            raise AssertionError("the former unit sampler passed a degree-six input")
        rng=Random(514577+level)
        # A live sampler draw and one original complete word in each paid sector.
        named=[blind.draw(rng,Fraction(1,4096))]
        for s in sector.sectors:
            part=s.unit.draw(rng,Fraction(1,2**18*m.size))
            picked=s.chosen | {s.surviving[i] for i in part}
            named.append(blind.fiber.lift(m.fill(picked,rng),rng))
        results=[]
        for j,x in enumerate(named):
            price,word=reader.native.complete(x)
            selected=score_word(price,word,obs,live)
            # On the unweighted K7 every choice of a single exception is valid.
            if j and (level or cells>1):
                assert (hub in selected)==(j==2)
            results.append((price,int(hub in selected),len(selected)))
        outputs.append((level,found,p,results))
        print("physical",cells,decorated,"clauses/hash",len(rows),digest,"level, inferred exception,",
              "true hub probability, complete (loss,hub,size):",outputs[-1],
              "branch",dict(sector.stats),flush=True)
    if cells==1:
        assert outputs[2][2]-outputs[0][2]>Fraction(1,2)
        matrix = tuple(tuple(price for price,_,_ in entries) for _,_,_,entries in outputs)
        print("full scored K7 words below the strict native cutoff",checked_hub_scores(decorated,matrix),
              "of 9",flush=True)
    if cells==2:
        assert outputs[1][2]-outputs[0][2]>Fraction(1,2)


if __name__=="__main__":
    for mode in sys.argv[1:] or ("typed","bare","decorated"):
        if mode=="typed":
            non_greedy()
            for cells in (2,8):
                typed(cells)
        elif mode in ("bare","decorated","two-bare","two-decorated"):
            raw(2 if mode.startswith("two-") else 1,mode.endswith("decorated"))
        elif mode in ("public-bare","public-decorated"):
            raw(1,mode.endswith("decorated"),public_change=True)
        else:
            raise ValueError(mode)
