"""Check the two expected optimized costs, repeated contacts, bridge extension and actual native words."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_common_axes_for_even_rows_in_a_compact_parity_fiber import bank_control
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from check_whole_component_pivot_laws import complete_corner_model
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from optimal_pivot_cost_on_parity_preserving_planted_companions import cycle_pieces,extend_across_bridges,fair_minimum,optimal_means
from preserving_all_row_parities_when_planting_a_compact_word import directed_rows,planted_twin
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def window(rows,x,half):
    model = ExteriorComponents(rows,half)
    ordered = directed_rows(rows,half)
    heads = sorted({abs(a) for _,a,_ in ordered})
    varying = {abs(a) for _,a,b in ordered if (x[abs(a)] ^ int(a < 0)) == (x[abs(b)] ^ int(b < 0))}
    active = sorted(varying)
    c_eligible = [c for c,local in model.by_component.items()
                  if any((x[abs(a)] ^ int(a < 0)) == (x[abs(b)] ^ int(b < 0)) for _,a,b in local)]
    if max(len(active),len(c_eligible)) > 12:
        raise ValueError("the exact orbit control exceeded its declared width")
    s_new = s_old = 0
    all_prices = []
    for bits in product(range(2),repeat=len(active)):
        plant = dict.fromkeys(heads,0)|dict(zip(active,bits,strict=True))
        twin = planted_twin(ordered,plant,half)
        price = literal_score(twin,optimal_word(twin,x))
        s_new += price
        all_prices.append(price)
    for bits in product(range(2),repeat=len(c_eligible)):
        ext = dict(x)
        for c,flip in zip(c_eligible,bits,strict=True):
            if flip:
                for v in model.sites[c]:
                    ext[v] ^= 1
        s_old += literal_score(ordered,optimal_word(ordered,ext))
    means = optimal_means(rows,x,half)
    assert means[:2] == (F(s_new,1 << len(active)),F(s_old,1 << len(c_eligible)))
    return means,(min(all_prices),max(all_prices))


def complete_bank(rng):
    model = complete_corner_model()
    zeros = dict.fromkeys((v for sites in model.sites.values() for v in sites),0)
    for _ in range(4):
        x = {v:rng.randrange(2) for v in zeros}
        means,span = window(model.rows,x,2)
        assert means == (50,50,0) and span[0] == 0
    heads = sorted({abs(a) for _,a,_ in directed_rows(model.rows,2)})
    plants = []
    for bits in product(range(2),repeat=len(heads)):
        twin = planted_twin(model.rows,dict(zip(heads,bits,strict=True)),2)
        # A signed flip of each two-site component fits its head and gives a perfect word.
        ext = zeros.copy()
        for sites in model.sites.values():
            for v in sites:
                ext[v] ^= bits[heads.index(min(sites))]
        assert literal_score(twin,optimal_word(twin,ext)) == 0
        fixed = zeros|dict.fromkeys(model.pivots,0)
        plants.append(literal_score(twin,fixed))
    values = []
    for d in (2,14,15):
        expected = sum(F(comb(d,a)*comb(d,b),1 << (2*d))*fair_minimum(a,b)
                       for a,b in product(range(d+1),repeat=2))/(2*d)
        values.append((d,expected,expected>F(3,32)))
    assert F(sum(plants),len(plants)) == 128 and values[0][1] == F(50,1024)
    assert values[-2][2] is False and values[-1][2] is True
    return len(model.rows),F(sum(plants),len(plants)),means,span,values


def repeated_contact(reverse):
    # At pivot 1 the two eligible rows use four distinct sites but meet the same actual component.
    rows = [(1,3,4),(-1,-5 if reverse else 5,-6 if reverse else 6),(2,3,-5)]
    fresh = 7
    for p in (1,2):
        for lit in (p,-p):
            missing = 15-sum(row[0] == lit for row in rows)
            for _ in range(missing):
                rows.append((lit,fresh,-(fresh+1)))
                fresh += 2
    model = ExteriorComponents(rows)
    x = {v:0 for sites in model.sites.values() for v in sites}
    means,_ = window(rows,x,15)
    assert means == (F(1,4),0 if reverse else F(1,2),1)
    return means


def bridge_control(rng):
    rows = []
    # Two triangles linked by a length-two bridge path; all other exteriors are padding trees.
    edges = ((1,2),(2,3),(3,1),(4,5),(5,6),(6,4),(3,7),(7,4))
    sites = 16
    for i,(a,b) in enumerate(edges,1):
        rows.append((i,sites+a,sites+b))
    fresh = 32
    for i in range(1,len(edges)+1):
        for lit,slots in ((i,14),(-i,15)):
            for _ in range(slots):
                rows.append((lit,fresh,fresh+1))
                fresh += 2
    core,pieces = cycle_pieces(rows)
    assert core == set(range(6)) and sorted(map(len,pieces)) == [3,3]
    results = set()
    model = ExteriorComponents(rows)
    for _ in range(24):
        p = {v:rng.randrange(2) for v in model.pivots}
        ext = {v:rng.randrange(2) for vs in pieces for v in vs}
        w,extra,allow = extend_across_bridges(rows,p,ext)
        assert all(w[v] == b for v,b in (p|ext).items()) and allow == 1
        results.add(extra)
    assert results == {0,1}
    return len(rows),len(core),len(pieces),sorted(results)


def native_scores(rng):
    old = bank_control(9)
    heads = {abs(a) for _,a,_ in directed_rows(old)}
    plant = {v:rng.randrange(2) for v in heads}
    source = planted_twin(old,plant)
    stats = []
    for decorated in (False,True):
        raw = [r for block in print_native(source,decorated)[2] for r in block]
        hidden,_ = transformed(raw,rng)
        rows,kind,mapping = recover_printed_junctions(hidden)
        model = ExteriorComponents(rows)
        x = {v:rng.randrange(2) for sites in model.sites.values() for v in sites}
        w = optimal_word(model.rows,x)
        cost = literal_score(rows,w)
        physical = _physical_word(hidden,rows,kind,mapping,w,cost)
        assert literal_score(hidden,physical) == cost
        stats.append((len(hidden),cost))
    return stats


if __name__ == "__main__":
    rng = Random(739031)
    print("Whole-component means, fixed pivots and the strict balance threshold",complete_bank(rng),flush=True)
    print("Both sharp repeat-contact corrections on sixty rows",repeated_contact(False),repeated_contact(True),flush=True)
    print("Literal bridge completion with two pinned cyclic pieces",bridge_control(rng),flush=True)
    print("Optimized pivots on both actual hidden companions",native_scores(rng),flush=True)
