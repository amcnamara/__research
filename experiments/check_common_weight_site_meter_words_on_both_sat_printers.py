"""Read the received signed bundle graph, program fixed-weight meter copies and score actual words."""

from fractions import Fraction as F
from random import Random

import networkx as nx

from check_regular_cold_queries_and_long_plane_spin_pairs import printed_bundle_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed, literal_score
from planar_cold_responses_on_hidden_sixty_site_stars import NativePlanePairs, pair
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_noisy_conditionals_on_cold_sat_row_bases import COLD, ERROR
from shortened_currents_and_sampled_star_equations import near_square_sample
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from soft_sixty_site_measurements_on_the_cold_sat_exterior import observe_scopes, referenced_word
from soft_site_parity_reads_on_subdivided_native_bundle_graphs import RawBundleProbes
from synthesizing_pauli_clause_updates import parity
from translated_signed_banks_with_a_nonlocal_planar_site_prior import four_star_carrier


def meter_template(decorated,rng):
    stars = [(p if j<15 else -p,2*j+1,2*j+2) for p in range(61,73) for j in range(30)]
    source = four_star_carrier(stars)
    packs = print_native(source,decorated)[2]
    printed,_ = transformed([r for block in packs for r in block],rng)
    raw,_,_ = recover_printed_junctions(printed)
    checks = SignedFourChecks(raw)
    signs = odd_target(raw,checks.pivots)
    banks = tuple(tuple(i for i in range(len(checks.pivots)) if (signs>>i)&1==bit) for bit in (0,1))
    assert tuple(map(len,banks))==(24,24)
    support = set(checks.sites)
    assert len(support)==60 and all({abs(j) for j in v}==support for v in checks.slots.values())
    return len(printed),banks


def measured_word(graph,decorated,rng,banks):
    edges = sorted(pair(*e) for e in graph.edges)
    source = printed_bundle_rows(edges,22,{edges[0]:22})
    blocks = print_native(source,decorated)[2]
    original,_ = transformed([r for pack in blocks for r in pack],rng)
    reader = NativePlanePairs(original)
    names = reader.checks.sites
    by_name = {v:j for j,v in enumerate(names)}
    bundles = [tuple(by_name[v] for v in block) for block in reader.bundles]
    full = [sum(1<<by_name[abs(v)] for v in reader.checks.slots[p]) for p in reader.checks.pivots]
    _,selected = near_square_sample(full,len(names),rng)
    assert len(selected)==(26*len(names)+24)//25
    gauge = rng.getrandbits(len(names))
    rows = [(reader.edges[i], ((reader.target>>i)&1)^parity(full[i]&gauge)) for i in selected]
    probes = RawBundleProbes(bundles,nx.Graph(reader.edges),rows)
    # One disjoint 48-address copy of the decoded physical template per actual named scope.
    active,seen,values = [],[],[]
    def reply(history,scope,copies):
        assert copies==24 and len(history)==len(seen)
        if history:
            old,sign = history[-1]
            assert old==seen[-1]
            active.append(tuple(48*(len(seen)-1)+j for j in banks[sign]))
        index = len(history)
        neutral = (48*index+banks[0][0],48*index+banks[1][0])
        assert neutral[0]!=neutral[1] and all(len(program)==24 for program in active)
        p = probes.read(history,scope,copies)
        seen.append(scope)
        values.append(p)
        return min(1,max(0,p+rng.choice((-ERROR,ERROR))))

    bits = observe_scopes(probes.scopes,gauge,reply,rng)
    word = referenced_word(probes.sites,bits)
    assert seen==probes.scopes and all(row.bit_count()==60 for row in seen)
    # Check both possible observed parities against the full ordinary copy counts.
    target_signs = {address:s for s,bank in enumerate(banks) for address in bank}
    for i,program in enumerate(active):
        bit = bits[i]^parity(seen[i]&gauge)
        for raw in (0,1):
            assert sum(raw^target_signs[j%48] for j in program)==24*(raw^bit)
    assert COLD**sum(1^target_signs[v] for v in (banks[0][0],banks[1][0]))==COLD
    high = {v:(word>>j)&1 for j,v in enumerate(names)}
    loss,raw = reader.checks.round_word({v:1+2*b for v,b in high.items()})
    out = _physical_word(original,reader.rows,reader.kind,reader.mapping,raw,loss)
    assert literal_score(original,out)==loss
    spin = {j:sum(high[v] for v in group)%2 for j,group in enumerate(reader.bundles)}
    improved,native = reader.word(spin)
    assert literal_score(original,native)==improved==0
    return (len(original),len(selected),len(seen),sum(p!=F(1,2) for p in values),
            F(3*len(reader.rows),32),loss,improved)


if __name__ == "__main__":
    rng = Random(808347)
    for decorated in (False,True):
        size,banks = meter_template(decorated,rng)
        print("Fully emitted 24-copy two-sign meter template",size,flush=True)
        for graph in (nx.complete_graph(4),nx.cubical_graph()):
            for _ in range(2):
                data = measured_word(graph,decorated,rng,banks)
                print("Original clauses, active rows, probes, nonfair forecasts, threshold and native losses",
                      data,flush=True)
