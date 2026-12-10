"""Check the full sector normalization with two signed exceptions, a cone over a grid, and exhaustive small deletion budgets."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import prod
from random import Random
import sys

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_blind_independent_set_laws_on_numbered_prisms import force_positive_temperature_draw, scramble, stream_digest
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_hidden_hub_sectors_in_received_sat_prisms import logical_model, tune_compensators
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from conditioning_on_exceptional_vertices_in_numbered_prism_laws import (
    ExceptionalHardCore, draw_numbered_with_exceptions, exception_reference, find_exceptions,
)
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from independent_sets_in_binary_measured_planar_sat_prisms import EnumeratedFeatureReference, compile_independent_sets, read_vertices
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, numbered_pair_stars, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices


def graph_controls():
    rng = Random(480321)
    cases = failures = nodes = 0
    for n in range(6, 11):
        for _ in range(32):
            graph = nx.gnp_random_graph(n, rng.uniform(.52, .96), seed=rng.randrange(2**31))
            forced = {v for v in graph if rng.randrange(9) == 0}
            activity = tuple(4 if v in forced else 1 for v in graph)
            possible = [s for budget in range(4) for s in combinations(range(n), budget)
                        if forced <= set(s) and all(len(graph[v].keys()-set(s)) <= 5 for v in graph if v not in s)]
            for budget in range(4):
                counter = Counter()
                feasible = [s for s in possible if len(s) <= budget]
                try:
                    got = find_exceptions(graph, activity, budget, counter)
                except ValueError:
                    assert not feasible
                    failures += 1
                else:
                    assert got in feasible and len(got) == len(feasible[0])
                nodes += counter["branch nodes"]
                cases += 1
    twin = nx.disjoint_union(nx.complete_graph(7), nx.complete_graph(7))
    found = find_exceptions(twin, [1]*14, 2, Counter())
    assert len(found) == 2 and found[0] < 7 <= found[1]
    regular = nx.disjoint_union_all([nx.complete_graph(7) for _ in range(13)])
    lower_nodes = Counter()
    try:
        find_exceptions(regular,[1]*len(regular),12,lower_nodes)
    except ValueError:
        assert lower_nodes["branch nodes"] == 13
    else:
        raise AssertionError("twelve vertices cannot dominate ninety-one degree-six sites")
    print("degree-six domination: 91 vertices, insufficient budget 12, one node per allowed depth",
          lower_nodes["branch nodes"],flush=True)
    print("exhaustive budgets, certified rejections, total search nodes, two-clique witness",
          cases, failures, nodes, found, flush=True)

    weighted_cases = priced = 0
    for n in range(3,9):
        for _ in range(12):
            graph = nx.gnp_random_graph(n, rng.random(), seed=rng.randrange(2**31))
            activity = [Fraction(1)]*n
            for v, factor in zip(rng.sample(range(n),2),(Fraction(1,7),Fraction(13,3)),strict=True):
                activity[v] = factor
            kernel = ExceptionalHardCore(graph,activity,limit=n)
            exact = Counter()
            for mask in range(1 << n):
                occupied = {v for v in graph if mask & (1 << v)}
                if not any(u in occupied and v in occupied for u,v in graph.edges):
                    key = frozenset(occupied.intersection(kernel.exceptions))
                    exact[key] += prod((activity[v] for v in occupied), start=Fraction(1))
            weights = kernel.weights(Fraction(1,2**18))
            assert exact.keys() == {s.chosen for s in kernel.sectors}
            distance = sum(abs(w/sum(weights) - exact[s.chosen]/sum(exact.values()))
                           for s,w in zip(kernel.sectors,weights,strict=True))/2
            assert distance < Fraction(1,2**14)
            weighted_cases += 1
            priced += len(kernel.sectors)
    print("exact rational activity comparisons, compatible normalized sectors", weighted_cases,priced,flush=True)


def grid_partition(side):
    rows = [r for r in range(1 << side) if not r & (r << 1)]
    ways = {0: 1}
    for _ in range(side):
        ways = {r: sum(p for s,p in ways.items() if not s & r) for r in rows}
    return sum(ways.values())

def hub_margins():
    cases = 0
    first = {}
    for cells in range(1,121):
        b = 7**cells
        crossings = [None,None]
        for level in range(6*cells+1):
            x = 4**level
            gap = Fraction(x,b+x) - Fraction(1,b+1)
            denominator = (b+x)*(b+1)
            for i,(k,price) in enumerate(((4,(3*b-1)*x-b*(b+5)), (2,(b-1)*x-b*(b+3)))):
                assert price != 0 and (gap > Fraction(1,k)) == (price > 0)
                assert abs(gap-Fraction(1,k)) >= Fraction(1,k*denominator)
                if price > 0 and crossings[i] is None:
                    crossings[i] = level
            # The logical site count N is at least the number of decoded variables.
            assert 8*denominator < 1 << (13*(6*cells+1)+217)
            cases += 1
        if cells in (1,2,8):
            first[cells] = crossings
    assert first == {1:[2,2],2:[3,3],8:[11,12]}
    print("signed hub dose choices, first levels crossing one-quarter and one-half",cases,first,flush=True)

def numbered_streams():
    # Reference hashes from the signed out-of-place producer at 823c342f.
    expected = ("da67e1e6f7d2a5bf59ef0282dbc52a46ab75e3fc111c7ab3a173a615d205d88b",
                "cac65e371ecca70b19a5a299caa95fef61726cbaef6a3d2c5032dd94c9261a32",
                "402dc685456fa93c1429ad787fd2710f1e5d0afbbc418a8f13557840914453bd",
                "85afa78cfbf40eaf8efbe23d9e2fa21832541834d35a64a928bb93e09df5158c")
    seen = []
    for decorated in (False,True):
        for centers in ((0,), (1,0)):
            native,masks = numbered_pair_stars([(0,1,1,2),(0,2,0,1),(1,2,1,3)],3,centers,decorated,4117)
            data = repr((native.printed,sorted(native.mapping.items()),masks)).encode()
            seen.append(sha256(data).hexdigest())
    assert tuple(seen) == expected
    print("four ordered clause/map/bundle hashes match the original producer",flush=True)


def grid_control(side):
    graph = nx.convert_node_labels_to_integers(nx.grid_2d_graph(side, side))
    hub = len(graph)
    graph.add_edges_from((v, hub) for v in range(hub))
    empty = grid_partition(side)
    level = 0
    while 4**level < empty:
        level += 1
    job = tune_compensators(compile_independent_sets(graph, 0), {hub: level})
    model = logical_model(job, 170389)
    selected = ExceptionalHardCore(model.graph, model.activity, limit=1)
    found, = selected.exceptions
    assert model.graph.degree[found] == hub and model.activity[found] == 4**level
    weights = selected.weights(Fraction(1, 2**13*model.size))
    assert all(abs(got/exact-1) < Fraction(1, 2048) for got,exact in zip(weights, (empty,4**level), strict=True))
    residual = model.graph.subgraph(set(model.graph) - {found})
    assert nx.is_isomorphic(residual, nx.grid_2d_graph(side, side))
    chosen = selected.draw(Random(1838493), Fraction(1, 2**13*model.size))
    logical = model.fill(chosen, Random(19803))
    original = {i for i,(f,b) in enumerate(job.decoding) if (sum((logical >> v) & 1 for v in job.features[f]) % 2) ^ b}
    assert (hub in original) == (found in chosen)
    assert all(u not in original or v not in original for u,v in graph.edges)
    assert all(sum((logical >> v) & 1 for f in sites for v in job.features[f]) % 2 == rhs for sites,rhs in job.checks)
    print("typed inferred grid side, variables, flips, exact weights, selected sites, residual subproblems",
          side, model.size, level, (empty,4**level), len(original),
          sum(s.unit.stats["subproblems"] for s in selected.sectors), flush=True)


def measured_pair(decorated, *, registered=False):
    # The path excludes joint occupation; the star allows all four choices at leaves 1 and 2.
    source = [(nx.path_graph(3), {():2, (1,):4, (2,):8}),
              (nx.star_graph(3), {():3, (1,):8, (2,):8, (1,2):32})]
    jobs = [tune_compensators(compile_independent_sets(g, 0, 4), {1:1, 2:1}) for g,_ in source]
    rich, _ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=798381 + int(decorated))
    rows = case.native.printed
    pins = physical_pins(case, case.frame(0, Random(860319)))
    reader = NumberedFewFieldSAT(rows)
    digest = stream_digest(rows)
    assert digest == ("068723b27ed62af67f84abf03169398e583019613d6499e65229d28127de4145",
                      "df513d5123c665575bc2b21337a8513fa3f06c13dcfb767f914540fbcfeca3b7")[decorated]
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    registered_words = []
    registered_prices = []
    sector_scores = []
    prices = ObservedFramePrices.received(reader) if registered else None
    for (graph,expected),job in zip(source, jobs, strict=True):
        original = job.physical(case)
        received = scramble(original, 881721)
        ref = exception_reference(reader, pins, received, limit=2, weight=weight)
        kernel = ref.hard_core
        assert len(kernel.exceptions) == 2 and len(kernel.sectors) == len(expected)
        assert all(ref.model.activity[v] == 4 for v in kernel.exceptions)
        weights = kernel.weights(Fraction(1, 2**20))
        total = sum(expected.values())
        assert abs(sum(weights)/total-1) < Fraction(1, 2**15)
        decoder = job.decoder(case)
        marked = (1,2)
        rng = Random(812329)
        realized = {}
        scores = []
        for sector,amount in zip(kernel.sectors, weights, strict=True):
            residual = sector.unit.draw(rng, Fraction(1, 2**20))
            sites = sector.chosen.union(sector.surviving[v] for v in residual)
            x = ref.fiber.lift(ref.model.fill(sites, rng), rng)
            price,word = reader.native.complete(x)
            assert literal_loss(rows, word, set(word)) == price
            assert all(word[v] == bit for v,bit in pins.items())
            assert all(sum(word[v] for v in names) % 2 == bit for names,bit in original+received)
            old = read_vertices(decoder, word)
            assert all(u not in old or v not in old for u,v in graph.edges)
            key = tuple(v for v in marked if v in old)
            assert key not in realized and abs(amount/expected[key]-1) < Fraction(1, 2**15)
            assert abs(amount/sum(weights)-Fraction(expected[key],total)) < Fraction(1, 2**15)
            realized[key] = expected[key]
            scores.append((key,price))
        assert realized == expected
        sector_scores.extend(price for _,price in scores)
        gap = force_positive_temperature_draw(ref)
        exact = EnumeratedFeatureReference(reader,pins,received,weight=weight)
        assert exact.floor == ref.model.floor and exact.g == ref.model.constant*total
        print("numbered", decorated, "rows/hash", len(rows),digest, "number of vertices, exact sectors, sum,",
              "native scores and forced positive gap",len(graph),realized,total,scores,gap,flush=True)
        if registered:
            seed = 903011 + len(graph)
            named = ref.draw(Random(seed))
            price, word = reader.native.complete(named)
            if len(graph) == 3:
                assert (price,word) == draw_numbered_with_exceptions(rows,pins,received,Random(seed),
                                                                     limit=2,weight=weight)
            assert literal_loss(rows,word,set(word)) == price
            assert all(word[v] == bit for v,bit in pins.items())
            assert all(sum(word[v] for v in sites) % 2 == rhs for sites,rhs in received+original)
            old = read_vertices(decoder,word)
            assert all(u not in old or v not in old for u,v in graph.edges)
            a,b,c = prices.prices(named).actual
            assert price == a+b+c
            registered_words.append(word)
            registered_prices.append(repeats*(a+b)+c)
    cutoff = Fraction(45*len(reader.native.rows),16)
    assert cutoff == Fraction(11115,4)
    assert sum(score < cutoff for score in sector_scores) == (7 if decorated else 1)
    if registered:
        pivots,names,count,costs = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,registered_words)
        assert list(costs) == registered_prices
        print("registered",decorated,"repetitions, physical pivots,names,clauses, scores and strict cutoff",
              repeats,pivots,names,count,costs,Fraction(45*pivots,16),flush=True)


if __name__ == "__main__":
    for mode in sys.argv[1:] or ("typed","bare","decorated"):
        if mode == "typed":
            graph_controls()
            hub_margins()
            grid_control(6)
        elif mode == "producer":
            numbered_streams()
        elif mode in ("bare","decorated","registered-bare","registered-decorated"):
            measured_pair(mode.endswith("decorated"), registered=mode.startswith("registered-"))
        else:
            raise ValueError(mode)
