"""Census required overlaps, exercise both old shores, then read every named row."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
from types import SimpleNamespace

import networkx as nx

from all_matching_sizes_on_measured_sat_prism_ports import MonomerShore
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_shared_matching_ports_on_the_numbered_sat_prism import active, arguments, reject
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins, sector_count
from conditioning_on_exceptional_vertices_in_numbered_prism_laws import ExceptionalHardCore
from disjoint_name_pairs_at_the_original_planar_sat_floor import port_layout
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from mixed_private_gates_from_received_prism_observations import PrivateGateShore
from nested_coverage_in_measured_prism_conflicts import NestedShore
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, MatchingShore
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from random_column_bases_on_affine_sat import columns_of
from shore_syndrome_intersections_on_numbered_sat_prisms import ShoreAlphabet, ShoreTrellis, block_profile, kernel_order
from required_cliques_in_signed_measured_prism_conflicts import ModuleShore, small_modules
from required_triangles_in_line_graphs_of_measured_prism_ports import (
    ReceivedTriangularReference, TriangleProgram, TriangularShore, restrictions, root_edges,
)
from signed_prism_ports_as_general_perfect_matchings import GeneralShore, exact_count
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference, GuardedPrism, ThreeFillShore


def line(root, rng):
    pairs = sorted(tuple(sorted(e)) for e in root.edges)
    rng.shuffle(pairs)
    code = {e: i for i, e in enumerate(pairs)}
    graph = nx.empty_graph(len(pairs))
    graph.add_edges_from((code[x], code[y]) for x, y in combinations(pairs, 2) if set(x) & set(y))
    return graph, code


def all_mates(graph):
    pairs = {}

    def more(free):
        if not free:
            yield pairs
            return
        u = min(free, key=lambda x: len(graph[x].keys() & free))
        for v in graph[u].keys() & free:
            pairs[u], pairs[v] = v, u
            yield from more(free-{u, v})
            del pairs[u], pairs[v]

    yield from more(set(graph))


def measured(program):
    totals = Counter()
    count = 0
    for mate in all_mates(program.graph):
        count += 1
        values = program.port.values(mate)
        base = frozenset().union(*(program.read[j] for j, b in values.items() if b))
        extras = [list(zip(options, (m/sum(masses) for m in masses), strict=True))
                  for options, masses in program.closed]
        for outcome in product(*extras):
            group = base.union(*(s for s, _ in outcome))
            totals[group] += program.scale*prod(w for _, w in outcome)
    assert exact_count(program.graph) == count
    return totals


def census(g, weights, requests):
    result = {}
    for s in [[], *nx.enumerate_all_cliques(nx.complement(g))]:
        key = frozenset(s)
        if all(r & key for r in requests):
            result[key] = prod((weights[v] for v in s), start=F(1))
    return result


def compare(g, weights, requests, rng, draw=False):
    expected = census(g, weights, requests)
    try:
        p = TriangleProgram(g, weights, requests)
    except EmptyShore:
        assert not expected
        return expected
    assert expected and measured(p) == expected
    if draw:
        assert frozenset(p.draw(exact_count, rng)) in expected
    return expected


def triangles(code, sites):
    return [frozenset(code[e] for e in combinations(sorted(t), 2)) for t in sites]


def local():
    rng = Random(2321)
    g, code = line(nx.complete_graph(5), rng)
    star = frozenset(code[0, i] for i in (1, 2, 3))
    cycle, = triangles(code, [(0, 1, 2)])
    for w, totals in [(F(1), (12, 12)), (F(4), (24, 15)), (F(1, 4), (9, F(45, 4)))]:
        weights = {r: (w if r == code[0, 3] else F(1)) for r in g}
        for j, q in enumerate((star, cycle)):
            c = compare(g, weights, [q], rng, draw=True)
            assert sum(c.values()) == totals[j]
            assert sum(cost for picks, cost in c.items() if code[3, 4] in picks) == 2+j
            assert restrictions(root_edges(g), [q])[3] == j
    checks = zeros = lifts = 0
    ts = triangles(code, combinations(range(5), 3))
    for mask in range(1 << len(ts)):
        requests = [q for j, q in enumerate(ts) if mask >> j & 1]
        weights = {r: F(2)**rng.randint(-1, 1) for r in g}
        got = compare(g, weights, requests, rng)
        zeros += not got
        checks += 1
        lifts += len(got)
    # Complementing edges of K4 preserves *labels* of the conflict system and swaps roles.
    small, names = line(nx.complete_graph(4), rng)
    t, = triangles(names, [(0, 1, 2)])
    ends = {v: frozenset(e) for e, v in names.items()}
    dual = {v: frozenset(range(4))-e for v, e in ends.items()}
    assert all(bool(ends[i] & ends[j]) == bool(dual[i] & dual[j]) for i, j in combinations(small, 2))
    assert [restrictions(m, [t])[3] for m in (ends, dual)] == [1, 0]
    qs = [frozenset(s) for s in nx.enumerate_all_cliques(small)]
    for pair in product(qs, repeat=2):
        got = compare(small, {i: F(2)**rng.randint(-1, 1) for i in small}, pair, rng)
        zeros += not got
        checks += 1
        lifts += len(got)
    for n, sets, ways in [
            (6, [(0, 1, 3), (1, 2, 4), (0, 2, 5)], 2),
            (7, [(i, (i+1) % 7, (i+3) % 7) for i in range(7)], 0),
            (5, [(0, 1, i) for i in (2, 3, 4)], 4),
            (7, [(0, 1, 2), (2, 3, 4), (4, 5, 6)], 7)]:
        g, code = line(nx.complete_graph(n), rng)
        qs = triangles(code, sets)
        result = compare(g, {v: F(1) for v in g}, qs, rng, draw=True)
        assert len(result) == ways
    reject("line graph", root_edges, nx.star_graph(3))
    print("K5 masses (12,12) (24,15) (9,45/4) probe numerators (2,3), counts, zeros, label sets",
          checks, zeros, lifts, flush=True)

def widths(law, old, rows):
    N = law.n+12*len(law.ends)
    fiber = SimpleNamespace(columns=columns_of([(m, h) for _, m, h in rows], N),
                            target=sum(h << i for i, (_, _, h) in enumerate(rows)))
    directions = ShoreAlphabet(law, old, fiber).directions
    grouped, _ = kernel_order(directions)
    widths = [max(block_profile(directions, order)[0]) for order in (range(len(directions)), grouped)]
    if min(widths) > N.bit_length():
        reject("syndrome width", ShoreTrellis, law, old, fiber, N.bit_length())
    return widths, N.bit_length()

def flip(job, changes):
    def switch(tap):
        v, sign = tap
        return v, sign ^ int((v-len(job.prism))//12 in changes)

    job.checks = tuple((a, b, switch((a, d))[1] ^ switch((b, 0))[1]) for a, b, d in job.checks)
    job.probe = switch(job.probe)
    job.taps = tuple(map(switch, job.taps))


def growing(n, is_triangle, heterogeneous=False):
    root = nx.complete_graph(n)
    if heterogeneous:
        # Growing irregular holes and alternating doubled source orientations.
        t = n//3
        root.remove_edges_from((i, n-1-k) for i in range(t) for k in range(i+1))
    else:
        root.remove_edges_from([(0, n-1), (1, n-2)])
    rng = Random(745+n)
    g, code = line(root, rng)
    request = (code[0, 1], code[0, 2], code[1, 2] if is_triangle else code[0, 3])
    rows = [((u, 0), (v, 0)) for u, v in sorted(g.edges)]
    rows.append(tuple((i, 0) for i in request))
    job = GuardedPrism(None, *port_layout(len(g), rows, reserve=0))
    plus, minus = code[0, 3], code[2, 4]
    tilts = {plus: 0, minus: 1}
    if heterogeneous:
        tilts.update({code[i, i+1]: (i//2) % 2 for i in range(3, n-1, 2)})
    cursor = 3
    changes = set()
    for i in range(len(g)):
        if i in tilts:
            changes.add(cursor+tilts[i])
        d = g.degree(i)+int(i in request)+int(i == 0)
        cursor += 2*max(1, (d-1)//2)
    assert cursor == 3+job.source_edges
    flip(job, changes)
    args = arguments(job)
    sh = TriangularShore(*args)
    weights = {v: (F(4)**(1-2*tilts[v]) if v in tilts else 1) for v in g}
    assert sh.weights == weights
    assert sh.program.triangle_count == int(is_triangle)
    assert set(map(frozenset, g.edges)) == set(map(frozenset, sh.conflicts.edges))
    assert sh.required == (frozenset(request),)
    assert len(small_modules(g)) == len(g)
    cycle = [code[tuple(sorted([i, (i+1) % 5]))] for i in range(5)]
    assert nx.is_isomorphic(g.subgraph(cycle), nx.cycle_graph(5))
    mass = sum(census(g, weights, [frozenset(request)]).values())
    base = job.ground_factor*F(2)**sum(2*b-1 for b in tilts.values())
    assert sh.constant == base and sh.mass(exact_count) == mass*base
    for _ in range(2):
        word = sh.draw(exact_count, rng)
        assert all(((word >> a) ^ (word >> b)) & 1 == h for a, b, h in job.checks)
        bits = [(word >> a & 1)^h for a, h in job.taps]
        assert sum(bits[i] for i in request) == 1
        assert not any(bits[i] and bits[j] for i, j in g.edges)
    if n == 9:
        reject("no deletion set", ExceptionalHardCore, g, weights)
    if n == 7:
        reject("not a signed exact-one", MatchingShore, *args)
        reject("clique", MonomerShore, *args)
        reject("more than two nonunary", GeneralShore, *args)
        reject("more than two active", PrivateGateShore, *args)
        reject("cliques", ModuleShore, *args)
        reject("prime quotient", NestedShore, *args)
    print("root size, triangle, labels, joins, unweighted nodes, mass, widths and budget", n, is_triangle, len(g),
          len(job.checks), len(sh.graph), mass, widths(*args), flush=True)


def diamond(variant, reverse=False):
    # D=03, C=12, A=01, B=02. The last port asks for D or C.
    edges = [e for e in combinations(range(4), 2) if e != (0, 1)]
    rows = [tuple((u, 0) for u in s) for s in edges+[(2, 3, variant)]]
    job = GuardedPrism(None, *port_layout(4, rows, reserve=0))
    assert job.spare == 1 and job.source_edges == 8
    job.probe = (active(job.prism, 4)+2, 0)
    if not reverse:
        flip(job, {3, 6})
    else:
        # In the opposite shore every active A port reads 1 and B,C read 0.
        # Route the sole 1 of each satisfied service to A, omitting that port if needed.
        target = (1, 1, 0, 0)
        flip(job, {3+2*v+target[v] for v in range(4)})
        checks = list(job.checks[2:6])
        rest = iter(job.checks[6:])
        for k, row in enumerate(rows, start=11):
            sockets = iter((5, 6))
            for v, _ in row:
                a, _, d = next(rest)
                checks.append((a, active(job.prism, k)+(3 if target[v] else next(sockets)), d))
        assert next(rest, None) is None
        job.checks = tuple(checks)
    return job


def physical(decorated):
    jobs = [diamond(i) for i in (0, 1)]
    rich, _ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=8722+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(547)))
    prices = ObservedFramePrices.received(reader)
    R = 2*len(rich)+31
    q = grid_weight(COLD_CELL)**R
    (first, a), (other, b) = [j.physical(case) for j in jobs]
    assert a == b
    assert len(set(first)-set(other)) == 30
    words, expected = [], []
    for j, (job, mass, p) in enumerate(zip(jobs, (9072, 4212), (F(5, 7), F(4, 13)), strict=True)):
        obs, probe = job.physical(case)
        assert len(obs) == 584 and len({v for s, _ in obs for v in s}) == 1168
        assert not set(probe).intersection(pins) and all(set(probe).isdisjoint(s) for s, _ in obs)
        model = ReceivedTriangularReference(reader, pins, obs, weight=q)
        sh, = model.shores
        assert sh.mass(exact_count) == mass and sh.constant == 1296
        assert model.fiber.logical_count == 1 << 209 and model.fiber.lift_count == 1 << 6047
        assert model.law.q == q < F(1, 1 << (7*R))
        old = ComparedPrismReference(reader, pins, obs, weight=q)
        assert old.g == mass and ThreeFillShore(*arguments(job)).count == mass
        assert NestedShore(model.law, sh.old, model.fiber.logical).mass(None) == mass
        joint = []
        for x, y in product((0, 1), repeat=2):
            fixed = obs+(((probe[0],), x), ((probe[1],), y))
            fiber = NamedParityFiber(reader.native, model.ref, fixed)
            assert 2*fiber.lift_count == model.fiber.lift_count
            joint.append(F(sector_count(old, fiber), 2*mass))
        assert joint == [(1-p)/2, p/2, p/2, (1-p)/2]
        named = model.draw(Random(235+j), estimate=lambda graph, rel, delta, rng: exact_count(graph))
        assert model.law.energy(spins(model, named)) == model.law.floor
        cost, word = reader.native.complete(named)
        assert literal_loss(case.native.printed, word, set(word)) == cost
        assert all(word[u] == d for u, d in pins.items())
        assert all(word[u]^word[v] == d for (u, v), d in obs)
        bits = [(sum(word[v] for v in names)+d) % 2 for names, d in job.decoder(case)]
        assert bits[j]+bits[2]+bits[3] == 1
        assert all(not (bits[u] and bits[v]) for u, v in combinations(range(4), 2) if (u, v) != (0, 1))
        assert bits[0] == word[probe[0]] ^ word[probe[1]]
        a, b, c = prices.prices(named).actual
        assert cost == a+b+c
        words.append(word)
        expected.append(R*(a+b)+c)
        print("layout, probe, mass, joint, widths, acquired triangle count, draw", decorated, probe, mass,
              joint, [s.width for s in old.minima.shores], sh.program.triangle_count, bits, cost, flush=True)
    P, sites, rows, scores = checked_repeated_words(reader.native, reader.fibers.pinned, R, words)
    assert R == 487 and P == 389310 and tuple(expected) == scores
    print("repetition, pivots, sites, rows, registered scores, passes", R, P, sites, rows,
          scores, [16*loss < 45*P for loss in scores], flush=True)
    for j in (0, 1):
        obs, _ = diamond(j, reverse=True).physical(case)
        model = ReceivedTriangularReference(reader, pins, obs, weight=q)
        old = ComparedPrismReference(reader, pins, obs, weight=q)
        masses = [s.mass(exact_count) for s in model.shores]
        assert masses == old.minima.weights and sorted(masses) == [133*81, 3**18]
        print("both surviving, smaller fraction", min(masses)/sum(masses), flush=True)


if __name__ == "__main__":
    local()
    for n in (7, 8, 9, 10):
        for triangle in (False, True):
            growing(n, triangle)
    for triangle in (False, True):
        growing(10, triangle, heterogeneous=True)
    for layout in (False, True):
        physical(layout)
