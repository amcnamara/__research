"""Verify dual-basis placement, literal repairs, colored circuit supports and the graph cut price."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import networkx as nx

from a_satisfiable_charge_on_a_whole_component_cover import attach_charged_cycles, conjugate_cayley_graph
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_whole_component_pivot_laws import cycle_clique
from dispersing_the_signed_residual_of_a_ternary_row_basis import (
    dispersed_basis_word, dispersed_indices, native_basis_word, relation_columns,
)
from grouped_tree_selection import rank
from realizing_cut_defects_with_two_compact_pivot_terminals import graph_edge_source
from realizing_odd_words_on_covers_of_whole_components import decoded_odd_word
from whole_component_pivot_laws import model_from_rows, phase


def exhaustive_transversals(rng):
    count = 0
    for width in range(1,9):
        for _ in range(20):
            columns = [rng.randrange(16) for _ in range(width)]
            colors = [rng.randrange(4) for _ in range(width)]
            b = rank(columns)
            candidates = []
            for basis in combinations(range(width),b):
                if rank([columns[e] for e in basis]) == b:
                    candidates.append(len({colors[e] for e in basis}))
            chosen,mu = dispersed_indices(columns,colors)
            assert len(chosen) == rank([columns[e] for e in chosen]) == b
            assert max(candidates) == mu == len({colors[e] for e in chosen})
            count += 1
    return count


def basis_order_collision():
    base = cycle_clique(3,True,15)
    active = {c for c,sites in base.sites.items() if len(sites) == 3}
    old_core = {r for c in active for r in base.by_component[c]}
    added,second_core = attach_charged_cycles(base.rows,nx.complete_graph(4))
    model = model_from_rows(added)
    shared, = [c for c,rows in model.by_component.items() if set(rows)&old_core and set(rows)&set(second_core)]
    loc = model.by_component[shared]
    first = next(r for r in loc if r in old_core)
    second = next(r for r in loc if r in second_core)
    rr = [r for r in model.rows if r not in (first,second)]+[first,second]
    raw,_,_,defects = decoded_odd_word(rr)
    assert defects == (len(rr)-2,len(rr)-1)
    counts = Counter(abs(v) for row in rr for v in row)
    for idx,truth in ((len(rr)-2,(0,0,0)),(len(rr)-1,(0,1,1))):
        before = rr[idx]
        updated = tuple(abs(v) if raw[abs(v)] == bit else -abs(v) for v,bit in zip(before,truth,strict=True))
        assert phase(updated) == phase(before)
        if before[0] != updated[0]:
            pad = next(j for j,(p,a,b) in enumerate(rr) if p == updated[0] and
                       counts[abs(a)] == counts[abs(b)] == 1)
            p,a,b = rr[pad]
            rr[pad] = -p,-a,b
        rr[idx] = updated
    fixed,old_loss,_,defects = decoded_odd_word(rr)
    assert literal_score(rr,fixed) == old_loss == 1 and len(defects) == 2
    for use_signs in (False,True):
        r = dispersed_basis_word(rr,use_signs=use_signs)
        assert r.nullity == len(r.support) == r.distinct == len(r.even_rows) == 2
        assert literal_score(rr,r.word) == r.cost == 0
    return rr


def dense_block(pivots,defects):
    """The row matroid of K_(P,30) has a single block; the planted all-zero word stays perfect."""
    raw = []
    for p in range(1,pivots+1):
        for j in range(30):
            a,b = pivots+2*j+1,pivots+2*j+2
            if j < 15:
                raw.append((p,-a,b))
            else:
                raw.append((-p,-a if (p,j) in defects else a,b))
    return raw


def signed_block_test():
    P = 17
    records = []
    for d in (set(),{(1,15)},{(1,15),(2,16)},{(1,15),(2,16),(3,17)}):
        rows = dense_block(P,d)
        old = {abs(v):0 for row in rows for v in row}
        assert literal_score(rows,old) == 0
        raw = dispersed_basis_word(rows,use_signs=False)
        signed = dispersed_basis_word(rows)
        b = 29*(P-1)
        assert raw.nullity == len(raw.support) == b and raw.distinct == 30
        assert signed.nullity == b and len(signed.blocks) == 1
        price = (0,1,2,b)[len(d)]
        assert len(signed.support) == price
        assert signed.cost == literal_score(rows,signed.word)
        if len(d) < 3:
            assert signed.cost == 0
        if len(d) >= 2:
            cols,syn,_ = relation_columns(rows)
            assert syn and syn not in cols
            target = set(cols)
            assert any((syn^x) in target for x in target) == (len(d) == 2)
        records.append((len(rows),len(d),raw.nullity,len(signed.support),signed.distinct,
                        len(signed.even_rows),signed.before_flips,signed.cost))
    return records


def connected_cut_controls(rng):
    results = []
    for G in (nx.cycle_graph(3),nx.complete_graph(4),nx.complete_bipartite_graph(3,3),nx.petersen_graph()):
        source = graph_edge_source(G,nx.complete_graph(4))
        m = model_from_rows(source.rows)
        assert nx.girth(m.interaction) >= 6
        cols,_,_ = relation_columns(source.rows)
        for written in source.blocks.values():
            assert len({cols[e] for e in written}) == 1
        chi = G.number_of_edges()-len(G)+1
        assert max(map(int.bit_length,cols)) == chi
        observed = []
        boundaries = (list(product(range(2),repeat=len(G))) if len(G)<=6 else
                      [tuple(rng.randrange(2) for _ in G) for _ in range(10)])
        for bits in boundaries:
            fixed = dict(zip(sorted(G),bits,strict=True))
            word,errors = source.fixed_word(fixed)
            bad = sum(fixed[u] == fixed[v] for u,v in G.edges)
            assert len(errors) == bad
            assert all((len(set(group)&errors) % 2) == (fixed[u] == fixed[v])
                       for (u,v),group in source.blocks.items())
            assert literal_score(source.rows,word) <= bad
            observed.append(bad)
        actual = min(sum(b[i] == b[j] for i,j in G.edges) for b in product(range(2),repeat=len(G)))
        res = dispersed_basis_word(source.rows)
        assert res.nullity == chi and res.distinct == len(res.support) and res.cost == 0
        # Random individual occurrence signs preserve phase parity on each chosen edge gadget
        # only in aggregate. Every signing at balanced pivots still admits a perfect ordinary word.
        signed_rows = [(p,a*rng.choice((-1,1)),b*rng.choice((-1,1))) for p,a,b in source.rows]
        trial = dispersed_basis_word(signed_rows,use_signs=False)
        assert trial.cost == literal_score(signed_rows,trial.word) == 0
        results.append((len(G),len(source.rows),chi,len(boundaries),min(observed),actual,
                        len(res.even_rows),res.before_flips))
    return results


def native_words(rows,rng):
    result = []
    for G in (None,nx.complete_graph(4)):
        source = rows if G is None else graph_edge_source(G,nx.complete_graph(4)).rows
        if G is not None:
            source = [(p,rng.choice((-a,a)),rng.choice((-b,b))) for p,a,b in source]
        for decorated in (False,True):
            print_rows = [r for block in print_native(source,decorated)[2] for r in block]
            hidden,_ = transformed(print_rows,rng)
            physical,answer = native_basis_word(hidden)
            assert literal_score(hidden,physical) == answer.cost == 0
            result.append((len(source),len(hidden),answer.nullity,len(answer.support),
                           answer.distinct,len(answer.even_rows),answer.cost))
    return result


def girth_cell():
    cell = conjugate_cayley_graph(4)
    G = nx.cycle_graph(3)
    # This larger literal construction checks the geometry without a dense kernel computation.
    source = graph_edge_source(G,cell)
    model = model_from_rows(source.rows)
    core = nx.Graph()
    for _,a,b in model.rows:
        core.add_edge(abs(a),abs(b))
    exterior_girth, factor_girth = nx.girth(core),nx.girth(model.interaction)
    assert exterior_girth == 4 and factor_girth >= 8
    assert all(len(sites) in (2,4) for sites in model.sites.values())
    eta = F(1,2**25)
    unsigned_share = (1-F(1,30)-40*eta)/2
    assert unsigned_share > F(48,100) > F(3,32)
    return len(cell),nx.girth(cell),len(source.rows),exterior_girth,factor_girth,str(unsigned_share)


if __name__ == "__main__":
    rng = Random(2759103)
    print("Dual bases against exhaustive colored representatives",exhaustive_transversals(rng),flush=True)
    rr = basis_order_collision()
    print("A basis collision on two charges and its literal repair",(len(rr),1,0),flush=True)
    print("Signed correction dimensions in a high-nullity block",signed_block_test(),flush=True)
    print("Terminal words, graph-cut optima, ranks and literal repairs",connected_cut_controls(rng),flush=True)
    print("Shuffled microscopic words from the chosen residual",native_words(rr,rng),flush=True)
    print("A larger regular cell and the compact unsigned budget",girth_cell(),flush=True)
