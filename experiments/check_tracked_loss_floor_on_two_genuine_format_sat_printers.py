"""Draw named sites from the tracked Gibbs law on the original two microscopic SAT formats."""

from collections import Counter
from fractions import Fraction as F
from math import log
from random import Random

import networkx as nx

from check_regular_cold_queries_and_long_plane_spin_pairs import printed_bundle_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from efficient_site_priors_at_a_sampled_thermal_loss_floor import (
    StratifiedLossFloor, block_floor, canonical_sign, draw_thermal_sites, output,
    pilot_level, visible_span,
)
from planar_cold_responses_on_hidden_sixty_site_stars import NativePlanePairs, pair
from shortened_currents_and_sampled_star_equations import near_square_sample
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def benchmark(graph, decorated, rng):
    edges = sorted(pair(*e) for e in graph.edges)
    source = printed_bundle_rows(edges,22,{edges[0]:22})
    packs = print_native(source,decorated)[2]
    printed,_ = transformed([row for block in packs for row in block],rng)
    del packs
    reader = NativePlanePairs(printed)
    names = {v:j for j,v in enumerate(reader.checks.sites)}
    full = [sum(1<<names[abs(v)] for v in reader.checks.slots[p]) for p in reader.checks.pivots]
    raw, active = near_square_sample(full,len(names),rng)
    assert len(raw) == len(active) == (26*len(names)+24)//25
    physical_degrees = Counter(j for i in active for j in range(len(names)) if full[i]>>j&1)
    degree = max(physical_degrees.values())
    assert degree <= 66
    n = len(reader.bundles)
    selected = [reader.edges[i] for i in active]
    rows = tuple((1<<a)|(1<<b) for a,b in selected)
    signs = sum(((reader.target>>address)&1)<<i for i,address in enumerate(active))
    graph = nx.Graph(selected)
    observed = {e:(signs>>i)&1 for i,e in enumerate(selected)}
    assert any(sum(observed[pair(a,b)] for a,b in zip(c,c[1:]+c[:1]))%2 for c in nx.cycle_basis(graph))
    colors = nx.coloring.greedy_color(graph,strategy="largest_first")
    gens = [sum(((color>>j)&1)<<v for v,color in colors.items())
            for j in range(max(colors.values()).bit_length())]
    inner = visible_span(rows,gens)
    code = [output(rows,x) for x in range(1<<n)]
    loss = [(signs^v).bit_count() for v in code]
    mins = [block_floor(signs^v,inner) for v in code]
    # On these small controls select an explicit pilot yielding a strictly raised, feasible floor.
    for seed in range(100):
        level = pilot_level(rows,n,signs,inner,2,Random(seed))
        removed = sum(k < level for k in mins)
        if min(loss) < level and 0 < 2*removed <= len(code):
            break
    else:
        raise AssertionError("the small graph should exhibit a nonconstant calibrated floor")
    model = StratifiedLossFloor(rows,n,signs,inner,level,len(code),Random(505))
    densities = [model.density(signs^v) for v in code]
    assert sum(densities) == len(code) and {v for v in densities} <= {0,1,2}
    assert all(2*sum(d for d,v in zip(densities,code,strict=True) if v>>i&1) == len(code)
               for i in range(len(rows)))
    # Factor out the exact minimum in each endpoint before taking logarithms.
    def endpoint(weights):
        minimum = min(v for v,d in zip(loss,weights,strict=True) if d)
        normalized = sum(d*256.0**(minimum-v) for v,d in zip(loss,weights,strict=True) if d)/len(code)
        return (minimum-log(normalized)/log(256))/len(rows)
    truth, fake = endpoint([1]*len(code)),endpoint(densities)
    assert fake > truth and min(v for v,d in zip(loss,densities,strict=True) if d)==level
    outputs = []
    for gauge in (0,1):
        translated = signs ^ code[gauge]
        assert canonical_sign(rows,n,translated) == model.origin
        draw = draw_thermal_sites(rows,n,translated,level,model.density,2,F(1,256),rng,10000)
        assert draw is not None
        bundle_word,error,attempts = draw
        assert error == translated^code[bundle_word] and error.bit_count() >= level
        spins = {j:(bundle_word>>j)&1 for j in range(n)}
        high = {}
        for j,bundle in enumerate(reader.bundles):
            for v in bundle[1:]:
                high[v] = rng.randrange(2)
            high[bundle[0]] = spins[j]^(sum(high[v] for v in bundle[1:])%2)
        physical_high = sum(bit<<names[v] for v,bit in high.items())
        assert output([full[i] for i in active],physical_high)^translated == error
        # Score both the literal random Gibbs exterior and the constructive representative of its profile.
        direct_loss,raw_word = reader.checks.round_word({v:1+2*b for v,b in high.items()})
        named = _physical_word(printed,reader.rows,reader.kind,reader.mapping,raw_word,direct_loss)
        assert literal_score(printed,named) == direct_loss
        repaired,word = reader.word(spins)
        assert literal_score(printed,word) == repaired == 0
        outputs.append((attempts,error.bit_count(),direct_loss,repaired))
    return len(printed),len(names),len(active),degree,seed,level,truth,fake,outputs


if __name__ == "__main__":
    rng = Random(670091)
    for graph in (nx.complete_graph(4),nx.cubical_graph()):
        for decorated in (False,True):
            print("Printed clauses, sites, retained rows/degree, pilot/floor, true/fake risk, draws and losses",
                  benchmark(graph,decorated,rng),flush=True)
