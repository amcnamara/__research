"""Retune actual signed pivot addresses and score the recovered word on each native format."""

from collections import Counter
from fractions import Fraction as F
from random import Random

import networkx as nx

from check_regular_cold_queries_and_long_plane_spin_pairs import printed_bundle_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed, literal_score
from planar_cold_responses_on_hidden_sixty_site_stars import NativePlanePairs, pair
from rounding_noisy_conditionals_on_cold_sat_row_bases import ERROR, pinned_profile
from shortened_currents_and_sampled_star_equations import near_square_sample
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity
from translated_signed_banks_with_a_nonlocal_planar_site_prior import (
    ComplementRowCarrier, PlanarPriorRows, four_star_carrier,
)


def physical(graph, decorated, rng, search=pinned_profile, tolerance=ERROR, *, balanced=False):
    edges = sorted(pair(*e) for e in graph.edges)
    old = printed_bundle_rows(edges, 12, {edges[0]:12})
    blocks = print_native(four_star_carrier(old), decorated)[2]
    printed, _ = transformed([r for pack in blocks for r in pack], rng)
    del blocks
    reader = NativePlanePairs(printed)
    carrier = ComplementRowCarrier(reader.edges, reader.target)
    scopes = sorted(set(reader.edges))
    logical = [(edge,int(edge == scopes[0])) for edge in scopes for _ in range(22)]
    names = reader.checks.sites
    locations = {v:i for i,v in enumerate(names)}
    full_masks = [sum(1 << locations[abs(v)] for v in reader.checks.slots[p])
                  for p in reader.checks.pivots]
    initial = carrier.select(logical, 0)
    raw, active = near_square_sample([full_masks[i] for i in initial], len(names), rng)
    assert raw == active
    records = [logical[i] for i in active]
    if balanced:
        counts = Counter()
        for i,(edge,sign) in enumerate(records):
            records[i] = edge, sign ^ (counts[edge] % 2)
            counts[edge] += 1
    rows = [full_masks[initial[i]] for i in active]
    signs = [h for _,h in records]
    degrees = Counter(abs(v) for i in active
                      for v in reader.checks.slots[reader.checks.pivots[initial[i]]])
    assert max(degrees.values()) <= 66 and all(m.bit_count()==60 for m in rows)
    vertices = tuple(range(len(reader.bundles)))
    features = (vertices[::2],vertices[1:-1],vertices[:1])
    table = (2,0,1,1,0,2,1,1)
    gauge = rng.getrandbits(len(names))
    seen, peak = [], [0]

    def oracle(factors, at):
        switches = sum((h ^ signs[j]) << j for j,(h,_) in enumerate(factors))
        chosen = carrier.select(records, switches)
        assert len(set(chosen)) == len(rows)
        selected = [(reader.edges[i], (reader.target>>i)&1) for i in chosen]
        assert all(e == records[j][0] and h == factors[j][0] and full_masks[i] == rows[j]
                   for j,(i,(e,h)) in enumerate(zip(chosen,selected,strict=True)))
        weights = [w for _,w in factors]
        law = PlanarPriorRows(selected, features, table, 1, row_weights=weights)
        probability = law.miss(at)
        seen.append(at)
        peak[0] = max(peak[0], max(w.denominator.bit_length() for w in weights))
        return max(0,min(1,probability+rng.choice((-tolerance,tolerance))))

    site_word, pins = search(rows, signs, len(names), gauge, oracle, rng)
    high = {v:(site_word >> j)&1 for j,v in enumerate(names)}
    assert all(parity(rows[i]&site_word)^signs[i] == b for i,b in pins.items())
    direct, raw_word = reader.checks.round_word({v:1+2*bit for v,bit in high.items()})
    whole = _physical_word(printed,reader.rows,reader.kind,reader.mapping,raw_word,direct)
    assert literal_score(printed,whole) == direct
    bundle = {j:sum(high[v] for v in part)%2 for j,part in enumerate(reader.bundles)}
    structured, word = reader.word(bundle)
    assert literal_score(printed,word) == structured == 0
    assert set(seen) == set(pins)
    cutoff = F(3*len(reader.rows),32)
    return len(printed),len(names),len(rows),len(pins),len(seen),peak[0],cutoff,direct,structured


if __name__ == "__main__":
    rng = Random(362754)
    for graph in (nx.complete_graph(4),nx.cubical_graph()):
        for decorated in (False,True):
            print("Printed clauses, sites, retained rows, rank, reads, weight bits, cutoff and both losses",
                  physical(graph,decorated,rng),flush=True)
