"""Verify frozen physical retuning and parity-table reads on two complete native SAT printers."""

from collections import defaultdict
from fractions import Fraction as F
from random import Random

import networkx as nx

from check_regular_cold_queries_and_long_plane_spin_pairs import printed_bundle_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from cubic_fourier_accuracy import walsh
from planar_cold_responses_on_hidden_sixty_site_stars import NativePlanePairs, pair
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from synthesizing_pauli_clause_updates import parity
from translated_signed_banks_with_a_nonlocal_planar_site_prior import (
    ComplementRowCarrier, PlanarPriorRows, four_star_carrier,
)


def positive_only():
    rows = (1,2,3,4,5,7)
    signs = (0,1,1,0,1,0)
    feasible = 0
    for g in range(8):
        toggles = [parity(mask&g) for mask in rows]
        energy = [sum(parity(mask&x)^h^s for mask,h,s in zip(rows,signs,toggles,strict=True))
                  for x in range(8)]
        spectrum = walsh(energy)
        assert all(spectrum[mask] == -4*(-1)**(h^s)
                   for mask,h,s in zip(rows,signs,toggles,strict=True))
        required = [F(spectrum[mask],-4*(-1)**h) for mask,h in zip(rows,signs,strict=True)]
        feasible += all(c >= 0 for c in required)
        # Adding a new support does not change any of the above coefficients.
        assert spectrum[6] == 0
    assert feasible == 1
    return feasible


def direct(law, weight, pins):
    vertices = sorted(law.plane.graph)
    total = 0
    for word in range(1 << len(vertices)):
        spins = {v:(word>>j)&1 for j,v in enumerate(vertices)}
        if any(spins[a]^spins[b] != value for (a,b),value in pins.items()):
            continue
        losses = sum(spins[a]^spins[b]^h for (a,b),h in law.records)
        total += law.hot_weight(spins)*weight.numerator**losses*weight.denominator**(len(law.records)-losses)
    return total


def parity_tables(rng):
    comparisons = 0
    for n in (4,5,7):
        graph = nx.wheel_graph(n)
        edges = [pair(*e) for e in graph.edges]
        for _ in range(4):
            records = [(e,rng.randrange(2)) for e in edges]
            features = [tuple(v for v in graph if rng.randrange(2)) for _ in range(3)]
            table = [rng.randrange(3) for _ in range(8)]
            table[0] = 2
            weight = rng.choice((F(1,256),F(3,7),F(1)))
            law = PlanarPriorRows(records,features,table,weight)
            assert law.total == direct(law,weight,{})
            pins = {e:rng.randrange(2) for e in rng.sample(edges,2)}
            assert law.mass(pins) == direct(law,weight,pins)
            for i,(e,h) in enumerate(records):
                assert law.miss(i) == F(direct(law,weight,{e:1^h}),law.total)
                comparisons += 1
            assert law.hot_weight(law.sample(rng)) > 0
    return comparisons


def physical(rng, graph, decorated):
    edges = sorted(pair(*e) for e in graph.edges)
    source = printed_bundle_rows(edges,4,{edges[0]:4})
    pivots = sorted({abs(p) for p,_,_ in source})
    original_sign = odd_target(source,pivots)
    large = four_star_carrier(source)
    clones = sorted({abs(p) for p,_,_ in large})
    clone_sign = odd_target(large,clones)
    for j in range(len(pivots)):
        h = (original_sign >> j)&1
        assert [(clone_sign>>(4*j+i))&1 for i in range(4)] == [h,h,1^h,1^h]
    blocks = print_native(large,decorated)[2]
    hidden, _ = transformed([row for pack in blocks for row in pack],rng)
    del blocks
    reader = NativePlanePairs(hidden)
    carrier = ComplementRowCarrier(reader.edges,reader.target)
    counts = defaultdict(lambda: [0,0])
    for slots in reader.checks.slots.values():
        for lit in slots:
            counts[abs(lit)][lit<0] += 1
    assert set(map(tuple,counts.values())) == {(24,24)}
    assert all(len(part) == 8 for part in carrier.banks.values())
    vertices = tuple(range(len(reader.bundles)))
    edges = sorted(set(reader.edges))
    records = [(edge, int(edge == edges[0])) for edge in edges for _ in range(4)]
    active = carrier.select(records,0)
    assert len(set(active)) == len(records)
    graph = nx.Graph(edges)
    assert any(sum(pair(a,b)==edges[0] for a,b in zip(c,c[1:]+c[:1])) % 2
               for c in nx.cycle_basis(graph))
    features = (vertices[::2], vertices[1:-1], (vertices[0],))
    # An input-specified table with hard zeros and both even and odd physical spin characters.
    table = (2,0,1,1,0,2,1,1)
    signatures, results = set(), []
    first_gauge = rng.getrandbits(len(vertices))
    # Toggle one named bundle in the second run to exercise two distinct physical selections.
    for weight, gauge in ((F(3,7), first_gauge), (F(1,256), first_gauge ^ (1 << vertices[0]))):
        toggles = sum((((gauge>>a)^(gauge>>b))&1)<<i for i,((a,b),_) in enumerate(records))
        chosen = carrier.select(records,toggles)
        signed = [(reader.edges[p],(reader.target>>p)&1) for p in chosen]
        assert all(e == old and h == (h0^((toggles>>i)&1))
                   for i,((e,h),(old,h0)) in enumerate(zip(signed,records,strict=True)))
        law = PlanarPriorRows(signed,features,table,weight)
        assert law.total == direct(law,weight,{})
        address = rng.randrange(len(chosen))
        edge, h = signed[address]
        probability = law.miss(address)
        assert probability == F(direct(law,weight,{edge:1^h}),law.total)
        spins = law.sample(rng)
        assert law.hot_weight(spins) > 0
        # Complete the exact Gibbs exterior uniformly in each bundle parity fiber.
        site_bits = {}
        for j, names in enumerate(reader.bundles):
            for v in names[1:]:
                site_bits[v] = rng.randrange(2)
            site_bits[names[0]] = spins[j] ^ (sum(site_bits[v] for v in names[1:]) % 2)
        for p, ((a, b), _) in zip(chosen, signed, strict=True):
            slots = reader.checks.slots[reader.checks.pivots[p]]
            assert sum(site_bits[abs(v)] for v in slots) % 2 == spins[a] ^ spins[b]
        loss, word = reader.word(spins)
        assert literal_score(hidden,word) == loss == 0
        signatures.add(tuple(chosen))
        results.append((float(probability),loss))
    assert len(signatures) == 2
    return len(hidden),len(pivots),len(clones),len(vertices),results


if __name__ == "__main__":
    rng = Random(837191)
    print("Feasible original-sign translations out of eight and direct parity-table reads",
          positive_only(),parity_tables(rng),flush=True)
    for graph in (nx.complete_graph(4),nx.cubical_graph()):
        for decorated in (False,True):
            print("Native clauses, logical and physical pivot counts, bundles, probabilities and losses",
                  physical(rng,graph,decorated),flush=True)
