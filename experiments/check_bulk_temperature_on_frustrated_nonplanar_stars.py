"""Reconstruct both full-temperature signings from identical observed nonplanar scopes."""

from collections import defaultdict
from fractions import Fraction as F
from math import log
from random import Random

import networkx as nx

from check_regular_cold_queries_and_long_plane_spin_pairs import printed_bundle_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from full_temperature_marginals_on_signed_diamonds import DiamondBulkLaw, edge_key
from included_rows_at_one_common_sat_temperature import GRID_SIZE, grid_weight
from planar_cold_responses_on_hidden_sixty_site_stars import NativePlanePairs


def decorate(base):
    ready = max(base)+1
    groups = []
    for a, b in sorted(edge_key(*e) for e in base.edges):
        s, t, u, v = range(ready, ready+4)
        ready += 4
        groups.append(tuple(edge_key(i, j) for i, j in
                            ((a,s),(b,t),(s,u),(s,v),(t,u),(t,v),(u,v))))
    return groups


def layout(groups, far, near_square):
    records = []
    for i, edges in enumerate(groups):
        if near_square:
            center = 49+int(i < (3*len(groups)+4)//5)
            sizes = (40, 40, 4, 4, 4, 4, center)
        else:
            sizes = (8, 8, 1, 1, 1, 1, 7)
        for j, (edge, total) in enumerate(zip(edges, sizes, strict=True)):
            reversed_count = total if j == 5 else total//2 if far and j < 2 else 0
            records.extend((edge, int(c < reversed_count)) for c in range(total))
    return records


def endpoint(chart):
    z = chart.normalized_mass(F(1, 256))
    return (log(z.denominator)-log(z.numerator))/(len(chart.records)*log(256))


def finite_enumeration(rng):
    groups = decorate(nx.path_graph(3))
    records = layout(groups, False, False)
    vertices = sorted({v for edge, _ in records for v in edge})
    gauge = {v: rng.randrange(2) for v in vertices}
    records = [(edge, s ^ gauge[edge[0]] ^ gauge[edge[1]]) for edge,s in records]
    law = DiamondBulkLaw(records)
    words = list(range(1 << len(vertices)))
    failures = [[((x >> a) ^ (x >> b) ^ s) & 1 for (a,b),s in records] for x in words]
    for weight in (F(1), F(2, 3), F(1, 8), F(1, 256)):
        masses = [weight**sum(flags) for flags in failures]
        total = sum(masses)
        assert total/len(words) == law.normalized_mass(weight)
        for j in range(len(records)):
            assert law.failed(j, weight) == sum(p*f[j] for p,f in zip(masses, failures, strict=True))/total
        assert sum(law.failed(j, weight) for j in range(len(records)))/len(records) == law.mean_loss(weight)
        spins = law.sample(weight, rng)
        assert set(spins) == set(vertices)
    # Changing the frustrated arm makes the terminal transfer depend on its boundary.
    bad_edge = groups[0][5]
    try:
        DiamondBulkLaw([(edge, s ^ (edge == bad_edge)) for edge,s in records])
    except ValueError as err:
        assert "boundary loss enumerator" in str(err)
    else:
        raise AssertionError("accepted a nonconstant boundary table")
    return len(words), len(records), 4*len(records)


def truncated_torus(side):
    grid = nx.grid_2d_graph(side, side, periodic=True)
    graph = nx.Graph()
    for v in grid:
        a,b = v
        neighbors = (((a+1) % side,b),(a,(b+1) % side),((a-1) % side,b),(a,(b-1) % side))
        for j, n in enumerate(neighbors):
            graph.add_edge((v,n), (v,neighbors[(j+1) % 4]))
            graph.add_edge((v,n), (n,v))
    return nx.convert_node_labels_to_integers(graph, ordering="sorted")


def matched_control():
    base = truncated_torus(4)
    assert not nx.check_planarity(base)[0]
    groups = decorate(base)
    scores = []
    for far in (False, True):
        records = layout(groups, far, True)
        graph = nx.Graph(e for e,_ in records)
        names = 30*len(graph)
        occurrences = defaultdict(int)
        for (a,b), _ in records:
            occurrences[a] += 1
            occurrences[b] += 1
        assert len(records) == (26*names+24)//25 and max(occurrences.values()) == 120
        law = DiamondBulkLaw(records)
        scores.append(endpoint(law))
    assert scores[0] < .12019 < .12305 < scores[1]
    return len(base), len(graph), names, len(records), scores


def physical(rng, decorated):
    groups = decorate(nx.complete_bipartite_graph(3, 3))
    edges = [e for block in groups for e in block]
    copies = 12
    blocks = print_native(printed_bundle_rows(edges, copies, dict.fromkeys(edges, 4)), decorated)[2]
    printed, relabel = transformed([row for b in blocks for row in b], rng)
    del blocks
    reader = NativePlanePairs(printed)
    count = len(edges)*copies
    bundles = {frozenset(names): j for j, names in enumerate(reader.bundles)}
    original_to_read = {v: bundles[frozenset(abs(relabel[count+1+30*v+j]) for j in range(30))]
                        for v in range(len(bundles))}
    site = {v:i for i,v in enumerate(reader.checks.sites)}
    masks = [sum(1 << site[abs(v)] for v in reader.checks.slots[p]) for p in reader.checks.pivots]
    pool = defaultdict(lambda: [[], []])
    for i, edge in enumerate(reader.edges):
        pool[edge][(reader.target >> i) & 1].append(i)
    assert all(sorted(map(len, pair)) == [4, 8] for pair in pool.values())
    assert not nx.check_planarity(nx.Graph(pool.keys()))[0]
    unsigned, output = [], []
    for far in (False, True):
        choices = {e: sorted(parts, key=len, reverse=True) for e,parts in pool.items()}
        used = defaultdict(int)
        indices = []
        for (a,b), reversed_bit in layout(groups, far, False):
            e = edge_key(original_to_read[a], original_to_read[b])
            indices.append(choices[e][reversed_bit][used[e, reversed_bit]])
            used[e, reversed_bit] += 1
        rng.shuffle(indices)
        records = [(masks[i], (reader.target >> i) & 1) for i in indices]
        unsigned.append(sorted(mask for mask,_ in records))
        hidden = DiamondBulkLaw.from_masks(records)
        named = DiamondBulkLaw([(reader.edges[i], sign) for i, (_,sign) in zip(indices, records, strict=True)])
        for w in (F(1), F(7, 13), F(1, 256)):
            a = [hidden.failed(i, w) for i in range(len(indices))]
            assert a == [named.failed(i, w) for i in range(len(indices))]
            assert sum(a)/len(a) == hidden.mean_loss(w)
        score = endpoint(hidden)
        # Each fixed-temperature mean is a rational number obtained from the received signs.
        sweep = sum(float(hidden.mean_loss(grid_weight(j))) for j in range(GRID_SIZE))/GRID_SIZE
        assert abs(sweep-score) <= 1/(2*GRID_SIZE)
        assert (sweep > .12162) == far
        spins = named.sample(F(1, 256), rng)
        loss, word = reader.word(spins)
        assert loss == 0 and set(word.values()) <= {0, 1}
        output.append((len(indices), score, sweep, loss))
    assert unsigned[0] == unsigned[1]
    return len(printed), len(bundles), output


if __name__ == "__main__":
    rng = Random(72780)
    print("Direct assignments, included records, exact pinned marginals", finite_enumeration(rng), flush=True)
    print("Nonplanar cubic base, physical bundles/names, matched retained count, path losses", matched_control(), flush=True)
    for decorated in (False, True):
        print("Literal clauses, bundles, matched-scope included-row curves and native losses",
              physical(rng, decorated), flush=True)
