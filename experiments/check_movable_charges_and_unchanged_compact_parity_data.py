"""Verify named terminal costs, actual pool capacities, both physical printers and the twin loss identity."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random

import networkx as nx
import z3

from assigning_compulsory_parity_defects_to_compact_components import (
    color_source,exterior_binary_word,observed_errors,vacancy_matching,
)
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from check_whole_component_pivot_laws import complete_corner_model
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_component_pools_with_a_dense_odd_extension import attach_dense_rows,bounded_four_color_graph,dense_rows
from preserving_all_row_parities_when_planting_a_compact_word import directed_rows,head_weights,planted_twin,read_plant
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from whole_component_pivot_laws import model_from_rows,phase


def four_colorable(graph):
    colors = {v:z3.BitVec(f'color{v}',2) for v in graph}
    solver = z3.Solver()
    solver.add([colors[u] != colors[v] for u,v in graph.edges])
    return solver.check() == z3.sat


def small_source(G):
    cell = nx.complete_graph(4)
    return color_source(G,cell,[tuple(cell) for _ in cell],tuple(cell))


def single_and_graph():
    cell = nx.complete_graph(4)
    for hole in cell:
        assert set(vacancy_matching([tuple(cell)]*3,hole)) == set(cell)-{hole}
    one = small_source(nx.path_graph(2))
    tally = Counter()
    for a,b in product(range(4),repeat=2):
        word,overflow = one.extend({0:a,1:b})
        assert overflow == int(a == b)
        tally[overflow] += 1
        assert literal_score(one.rows,word) <= overflow
    controls = []
    for G in (nx.complete_graph(4),nx.complete_graph(5)):
        source = small_source(G)
        best,colors = min((sum(z[u] == z[v] for u,v in G.edges),z)
                          for z in product(range(4),repeat=len(G)))
        word,overflow = source.extend(dict(enumerate(colors)))
        assert overflow == best == len(G)-4 and literal_score(source.rows,word) <= best
        assert literal_score(source.rows,exterior_binary_word(source.rows)) == 0
        controls.append((len(G),len(source.rows),best,literal_score(source.rows,word)))
    for G,answer in ((nx.complete_graph(3),True),(nx.complete_graph(4),False)):
        bounded = bounded_four_color_graph(G)
        assert four_colorable(bounded) == answer
    return len(one.rows),dict(tally),controls


def pair_linear_pool():
    K = 41
    regular = [tuple((i+j)%K for j in (0,1,3,7)) for i in range(K)]
    extra = (9,17,25,33)
    source = color_source(nx.path_graph(2),nx.complete_graph(4),regular,extra)
    model = model_from_rows(source.rows)
    pool = [c for c in model.sites if len(model.sites[c]) > 2]
    assert len(pool) == K
    assert all(len(set(model.interaction[c]) & set(model.interaction[d])) <= 1 for c,d in combinations(pool,2))
    for hole in range(K):
        assert set(vacancy_matching(regular[1:],hole)) == set(range(K))-{hole}
    prices = []
    for pair in ((0,0),(1,2),(3,3)):
        word,cost = source.extend(dict(enumerate(pair)))
        prices.append((cost,literal_score(source.rows,word)))
    assert nx.girth(model.interaction) == 6
    return len(source.rows),len(pool),max(map(len,model.sites.values())),prices


def dense_extension():
    cell = nx.complete_graph(7)
    prime = 31
    scopes = [[(a,(y-a*x)%prime) for a in range(cell.number_of_edges())]
              for x in range(30) for y in range(prime)]
    filler = dense_rows(cell,scopes)
    model = model_from_rows(filler)
    odd = dict.fromkeys(model.pivots,0)|{v:1 for sites in model.sites.values() for v in sites}
    assert observed_errors(filler,odd) == (set(),0)
    one = small_source(nx.path_graph(2))
    raw,overflow = one.extend({0:0,1:0})
    result = attach_dense_rows(one.rows,filler,1)
    full = model_from_rows(result)
    count = sum(map(len,full.sites.values()))
    assert F(count,len(result)) < F(1,2)
    assert max(map(len,full.sites.values())) <= 15
    # Pin all original bits and all original defect positions. Every added row must remain odd.
    from conditional_implication_moments import solve_gf2
    names = sorted({abs(v) for row in result for v in row})
    index = {v:i for i,v in enumerate(names)}
    errors,_ = observed_errors(one.rows,raw)
    eq = [(1 << index[v],bit) for v,bit in raw.items()]
    eq.extend((sum(1 << index[abs(v)] for v in row),phase(row)^(e in errors)) for e,row in enumerate(result))
    x = solve_gf2(eq)
    assert x is not None
    w = {v:(x>>i)&1 for v,i in index.items()}
    assert observed_errors(result,w) == (errors,overflow) and literal_score(result,exterior_binary_word(result)) == 0
    return len(filler),len(result),count,str(F(count,len(result))),overflow


def hidden_words(rng):
    out = []
    for G in (nx.complete_graph(4),nx.complete_graph(5)):
        data = small_source(G)
        for decorated in (False,True):
            printed = [r for block in print_native(data.rows,decorated)[2] for r in block]
            hidden,_ = transformed(printed,rng)
            rows,kind,mapping = recover_printed_junctions(hidden)
            word = exterior_binary_word(rows)
            physical = _physical_word(hidden,rows,kind,mapping,word,0)
            assert literal_score(hidden,physical) == 0
            out.append((len(G),len(rows),len(hidden),0))
    return out


def twin_identity(rng):
    base = complete_corner_model()
    rows = directed_rows(base.rows,2)
    sites = sorted({abs(v) for row in rows for v in row})
    heads = sorted({abs(a) for _,a,_ in rows})
    words = [{v:rng.randrange(2) for v in sites} for _ in range(8)]
    weights = [head_weights(rows,w,2) for w in words]
    counts = []
    for mask in range(1 << len(heads)):
        plant = {v:(mask>>i)&1 for i,v in enumerate(heads)}
        twin = planted_twin(rows,plant,2)
        assert all(tuple(map(abs,a)) == tuple(map(abs,b)) and a[0] == b[0] and phase(a) == phase(b)
                   for a,b in zip(rows,twin,strict=True))
        assert literal_score(twin,read_plant(twin,2)) == 0
        prices = [literal_score(twin,w) for w in words]
        for w,weight,price in zip(words,weights,prices,strict=True):
            assert price == sum(k for h,k in weight.items() if w[h] != plant[h])
        counts.append(prices)
    for i,(w,weight) in enumerate(zip(words,weights,strict=True)):
        flipped = {v:(bit if v in base.pivots else 1-bit) for v,bit in w.items()}
        assert sum(weight.values()) == literal_score(rows,w)+literal_score(rows,flipped)
        assert sum(row[i] for row in counts)*2 == len(counts)*sum(weight.values())
    return len(rows),len(heads),len(counts),len(words),min(map(lambda w:sum(w.values()),weights))


if __name__ == "__main__":
    rng = Random(819304)
    print("All terminal colors, best graph overflow and literal words",single_and_graph(),flush=True)
    print("Every hole in a pair-linear actual component pool",pair_linear_pool(),flush=True)
    print("Dense odd attachment and unchanged named defects",dense_extension(),flush=True)
    print("Hidden four-color and critical negative physical words",hidden_words(rng),flush=True)
    print("Every signing of a fixed parity data set and the exact Hamming loss",twin_identity(rng),flush=True)
