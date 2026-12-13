"""Two received tilts on a reduced 25-vertex bridgeless exterior.

Keep the native print at strength one. Price registered repetitions by
multiplicity from the recovered stars, without allocating the enlarged file.
"""
import gc
from random import Random
from sys import argv
import networkx as nx
import numpy as np

from contracting_clean_phases_in_buffered_planar_sat import fill_order
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import stream_digest
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import marker
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from peeling_the_exterior_at_the_fixed_prism_calibration import (
    NumberedCyclicSAT,ParityReference,
)
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from tuning_the_connected_prism_front_at_one_fixed_back_length import (
    calibration, independent_set_print, physical_pins, triangle_rich_cubic, two_layers,
)

from check_named_degrees_and_errors_in_the_prism_tilt import count
from closing_the_degree_four_prism_exterior_around_a_deleted_edge import closed_front


def weighted_scan(native, pinned, repeats, words):
    """Charge the received clauses by their pivot, copying all private bits identically."""
    pivots = {x:i for i,x in enumerate(native.checks.pivots)}
    counts = np.array([repeats if row & ~pinned else 1 for row in native.rows],dtype=np.int64)
    owner = np.full(max(map(abs,native.mapping.values()))+1,-1,dtype=np.int32)
    for x,i in pivots.items():
        owner[abs(native.mapping[x])] = i
    cursor = max(abs(x) for row in native.source for x in row)+1
    step = 13 if native.decorated else 10
    for row in native.source:
        p, = {abs(x) for x in row if abs(x) in pivots}
        for j in range(1,step+1):
            owner[abs(native.mapping[cursor+j])] = pivots[p]
        cursor += step
    bits = np.zeros(len(owner),dtype=np.uint8)
    for i,word in enumerate(words):
        bits[np.fromiter(word,dtype=np.int32)] |= np.fromiter(word.values(),dtype=np.uint8)<<i
    scores = [0]*len(words)
    total = 0
    for j in range(0,len(native.printed),65536):
        rows = np.array(native.printed[j:j+65536],dtype=np.int32)
        names = np.abs(rows)
        labels = owner[names]
        star = labels.max(axis=1)
        assert np.all(star>=0) and np.all((labels<0)|(labels==star[:,None]))
        weights = counts[star]
        total += int(weights.sum())
        for i in range(len(words)):
            fail = np.all(((bits[names]>>i)&1)==(rows<0),axis=1)
            scores[i] += int(weights[fail].sum())
    return int(counts.sum()),total,scores


def small_replay():
    # Validate the compressed price against actual new names on small prints.
    from check_registered_cyclic_planar_sat_words import checked_repeated_words
    for decorated in (False,True):
        case = independent_set_print(nx.cycle_graph(4),decorated,repeats=1,seed=41653)
        reader = NumberedCyclicSAT(case.native.printed)
        rng = Random(19574)
        words = [reader.native.complete(rng.getrandbits(len(reader.native.sites)))[1] for _ in range(2)]
        for repeats in (2,3,7):
            args = reader.native,reader.fibers.pinned,repeats,words
            p,n,m,costs = checked_repeated_words(*args)
            assert (p,m,list(costs))==weighted_scan(*args)
            print("fresh names",decorated,repeats,n,m,costs,flush=True)


def small(k):
    # Close a single payload and its dummy by a path of five new sites.
    front = closed_front(nx.complete_graph(7),1,k,0,1,0,attachment=lambda:marker(1,0))
    u,n=4+20,4
    a, = set(front[u])-set(range(u,len(front)))
    b, = set(front[u+6])-set(range(u,len(front)))
    front.remove_nodes_from(list(range(u,len(front))))
    nx.add_path(front,[a,*range(u,u+5),b])
    J = front.subgraph(range(n,len(front)))
    assert len(J)==25 and J.number_of_edges()==50
    assert not list(nx.bridges(J))
    return front

def exact_bins(g):
    off = count(g.subgraph(set(g)-{0,1}))
    return off,count(g)-off


def physical(decorated):
    fronts = [small(k) for k in (0,1)]
    assert dict(fronts[0].degree())==dict(fronts[1].degree())
    back = calibration(29,1)
    plans = [two_layers(g,back) for g in fronts]
    rich,_ = triangle_rich_cubic(plans[0].prism)
    widths = []
    for plan in plans:
        n = len(plan.prism)
        graph = nx.empty_graph(plan.prism.number_of_edges())
        for a,b,_ in plan.checks:
            u,v = (a-n)//12,(b-n)//12
            if u!=v:
                graph.add_edge(u,v)
        widths.append(fill_order(graph)[1])
    assert widths==[33,29]
    print("initial",len(rich),len(plans[0].checks),widths,flush=True)
    case = independent_set_print(rich,decorated,repeats=1,seed=41653)
    pins = physical_pins(case,case.frame(0,Random(8147)))
    printed = case.native.printed
    received = [plan.physical(case) for plan in plans]
    reader = NumberedCyclicSAT(case.native)
    del case
    initial,pair = received[0]
    assert not set(pair).intersection(pins) and len(initial)==11429
    digest = stream_digest(printed)
    if not decorated:
        assert digest=="9db25b6c2794f5ad1ffb3a6eaafe7b6580fbd62525073614df87eab4d9bd80b7"
    print("input",decorated,digest,len(printed),pair,len(initial),flush=True)
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    words,prices = [],[]
    source = ObservedFramePrices.received(reader)
    print("reader",len(reader.native.sites),flush=True)
    for k,plan in enumerate(plans):
        obs,actual = received[k]
        assert actual==pair and len(obs)==len(initial) and (obs==initial)==(k==0)
        assert plan.common==27
        model = ParityReference(reader,pins,obs,weight=weight)
        rows = {}
        decoded = {}
        print("decoded",k,len(model.fiber.logical),flush=True)
        for sh,(marks,c,_) in zip(model.shores,model.inspect(pair,price=False),strict=True):
            g = sh.graph
            assert c==0 and len(marks)==2 and g.has_edge(*marks)
            target = fronts[k] if len(g)==29 else back
            seen = g.copy()
            expected = target.copy()
            nx.set_node_attributes(seen,{i:i in marks for i in g},"tap")
            nx.set_node_attributes(expected,{i:i<2 for i in target},"tap")
            assert nx.is_isomorphic(seen,expected,node_match=lambda x,y:x["tap"]==y["tap"])
            assert sh.constant==plan.common
            unmarked = count(g.subgraph(set(g)-marks))
            masses = sh.constant*unmarked,sh.constant*(count(g)-unmarked)
            assert masses==tuple(plan.common*m for m in exact_bins(target))
            rows[len(g)] = masses
            decoded[len(g)] = sh,marks
        assert len(rows)==2
        print("both bins",rows,flush=True)
        # Restore an actual prescribed marker value on a received shore.
        rng = Random(8911+k)
        sh,marks = decoded[(29,33)[k]]
        key = min(marks) if k else None
        logical = sh.restore({v:int(i==key) for i,v in enumerate(sh.roots)},rng)
        named = model.fiber.lift(logical,rng)
        assert spins(model,named)==logical and model.law.energy(logical)==model.law.floor
        cost,word = reader.native.complete(named)
        assert all(word[v]==bit for v,bit in pins.items())
        assert all(word[u]^word[v]==bit for (u,v),bit in obs)
        assert word[pair[0]]^word[pair[1]]==k
        assert literal_loss(printed,word,set(word))==cost
        a,b,c = source.prices(named).actual
        assert a+b+c==cost
        words.append(word)
        prices.append(repeats*(a+b)+c)
        print("ground",k,tuple(word[v] for v in pair),cost,repeats*(a+b)+c,flush=True)
        del word,decoded,named,model
    p,clauses,costs = weighted_scan(reader.native,reader.fibers.pinned,repeats,words)
    assert list(costs)==prices and clauses==p*(570,750)[decorated]
    print("replay",repeats,p,clauses,costs,flush=True)


if __name__=="__main__":
    # The materialized clause tuples are acyclic. Collect between layouts.
    gc.disable()
    small_replay()
    for name in argv[1:] or ("bare","decorated"):
        if name=="small":
            continue
        assert name in ("bare","decorated")
        physical(name=="decorated")
        gc.collect()
