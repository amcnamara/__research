"""Acquire flow planes from signed clauses, including their series-pair collisions and native words."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from binary_fork_projection_on_numbered_sat import ForkFormula, fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_duplicate_fork_requests_on_numbered_sat import signed_print
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW, file_digest, native_score
from check_signed_fork_cycles_on_numbered_sat import emit_comparison
from check_the_remaining_parity_rank_on_signed_fork_rings import residual_rank
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from forest_phase_characters import basis
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from minimum_normal_coordinates_on_signed_fork_rings import (
    dependent_fork_numbered_pair, normal_dictionary, priced_fork_word, read_domains,
)
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from pair_projections_of_matchings_on_signed_horn_requests import matching_queries
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from reading_forbidden_flats_between_signed_fork_cycles import flat_fork_numbered_pair
from reading_signed_sat_multiplicities_with_two_calibrated_banks import numbered_occurrence_comparisons
from recovering_cubic_flows_from_signed_fork_planes import (
    flow_fork_assignment, flow_fork_numbered_pair, flow_fork_word, received_flow_solution,
)
from reframing_safe_matching_on_two_signed_sat_regions import signed_rows
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings, ordered_ring_ports
from source_affine_word_search import greedy_basis
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


RAW_FILES = {
    "two-flow-bare.rows": (1785240, 972561, "5cc61c112c52f084d174ea181cfea073515b83296a38a428703cd505daa08a82"),
    "two-flow-decorated.rows": (2349000, 1254441, "829104501a9adadbbfe50c2993c013b825784abdbb66d95f3b5c03bc7e2d5429"),
    "two-flow-cut-bare.rows": (1600560, 922429, "64e7a1677ab4bbb75345cc2cdaef70484d20f14197894706c310db8fd4c67bc9"),
    "two-flow-cut-decorated.rows": (2106000, 1175149, "59d56d80baaa8e4319c946d62c32f31c183c249dc02f7d677df02fa6130ab0bb"),
}


def theta_graph():
    graph = nx.MultiGraph()
    graph.add_edges_from([(0, 1)]*3)
    return graph


def joined_theta():
    graph = nx.MultiGraph()
    graph.add_edges_from([(0, 1), (0, 1), (2, 3), (2, 3), (0, 3), (1, 2)])
    return graph


def joined_bipartite(twist=False):
    graph = nx.disjoint_union(nx.complete_bipartite_graph(3, 3), nx.complete_bipartite_graph(3, 3))
    graph.remove_edges_from(((0, 3), (6, 9)))
    graph.add_edges_from(((0, 6), (3, 9)) if twist else ((0, 9), (3, 6)))
    return graph


def compact_program(graph, *, flip=True, marked=(), frustrated=False, link_corners=None):
    """Keep two sites per edge. The third diagonal direction appears only after projection."""
    edges = (sorted((min(v, w), max(v, w), k) for v, w, k in graph.edges(keys=True))
             if graph.is_multigraph() else sorted(tuple(sorted(e)) for e in graph.edges()))
    sites = {e: (2*i+1, 2*i+2) for i, e in enumerate(edges)}
    at = defaultdict(list)
    for e in edges:
        for v in e[:2]:
            at[v].append(sites[e])
    shared_pad = 2*len(edges)+1
    link_corners = link_corners or {}
    if set(marked) & set(link_corners):
        raise ValueError("each edge must carry a single local specification")
    private_pads = sorted(set(marked) | set(link_corners))
    private = {edge: shared_pad+i for i, edge in enumerate(private_pads, 1)}
    body = []
    for e, (a, b) in sites.items():
        pad = private.get(e, shared_pad)
        corners = [link_corners.get(e, 0)]
        if e in marked:
            corners = range(4) if frustrated else [0]*4
        for h in corners:
            body.extend(literal_row((a, b, pad), h | z << 2) for z in (0, 1))

    vertex_scopes = {tuple(sorted(ports[j] for ports in star)) for star in at.values() for j in (0, 1)}
    for scope in sorted(vertex_scopes):
        if len(set(scope)) != 3:
            raise ValueError("the vertex constraints need three distinct edge names")
        body.extend(literal_row(scope, h) for h in (0, 1, 2, 4, 7))
    if flip:
        body = [tuple(-v if abs(v) < shared_pad else v for v in row) for row in body]
    return shared_pad+len(private), tuple(body), sites


def supplied_flow(graph, sites, n, *, flip):
    """Known-graph color benchmark. Score against the same unreduced source coordinates."""
    labeled = graph.copy()
    for index, e in enumerate(sites):
        labeled.edges[e]["name"] = index
    word = dict.fromkeys(range(1, n+1), 0)
    actual = list(sites)
    for color in (1, 2, 3):
        chosen = matching_queries(labeled)({})
        assert chosen is not None
        for index in chosen:
            e = actual[index]
            a, b = sites[e]
            word[a] = (color & 1) ^ flip
            word[b] = (color >> 1) ^ flip
            labeled.remove_edge(*e)
    return word


def source_controls():
    totals = []
    for graph, classes, blocks in ((theta_graph(), 3, (1,)), (joined_theta(), 5, (1, 1)),
                                   (nx.complete_bipartite_graph(3, 3), 9, (6,)),
                                   (nx.cubical_graph(), 12, (8,)),
                                   (joined_bipartite(False), 17, (6, 6)),
                                   (joined_bipartite(True), 17, (6, 6))):
        n, body, sites = compact_program(graph)
        base = supplied_flow(graph, sites, n, flip=True)
        assert all(any(base[abs(v)] == (v > 0) for v in row) for row in body)
        enc = guarded_request_rings(n, body)
        counts, _, _, _ = ordered_ring_ports(enc)
        source = BinaryLowSource(counts)
        _, _, _, holes = read_domains(fork_formula(source))
        axes = greedy_basis(holes)
        d = 2*classes - len(basis(axes))
        assert d == 2*(classes-len(sites)+len(graph)-1) and d > 1
        assert len(normal_dictionary(holes, d)) == 2*classes and residual_rank(holes) == 0
        try:
            normal_dictionary(holes, 1)
        except ValueError:
            pass
        else:
            raise AssertionError("the excess-one constructor covered this graph")
        record = {}
        answer = flow_fork_word(counts, record)
        assert source.cost(answer) == 0 and record == {
            "classes": classes, "sheets": 2, "blocks": blocks, "marked_ones": 0}
        fixed = priced_fork_word(counts, 1, fixed_basis=True)
        fixed_loss = source.cost(fixed)
        assert fixed_loss >= len(graph)//2
        earlier = source.cost(distinct_or_safe_word(counts))
        assert earlier >= n
        totals.append((len(counts), classes, blocks, d, fixed_loss, earlier))
    print("Proper old clauses, edge classes, blocks, minimum excess, partial-basis and request losses",
          totals, flush=True)


def indistinguishable_graphs():
    """Two nonisomorphic cubic graphs have exactly the same projected signed planes."""
    permutation = (2, 0, 4, 1, 3)
    block = nx.Graph((i, 5+j) for i in range(5)
                     for j in (i, (i+1) % 5, permutation[i]))
    assert nx.edge_connectivity(block) == 3

    def squares(v):
        return sum(len(set(block[a]) & set(block[b])) - 1 for a, b in combinations(block[v], 2))

    assert (squares(0), squares(5)) == (3, 2)
    block.remove_edge(0, 5)
    body = nx.compose(block, nx.relabel_nodes(block, {v: v+10 for v in block}))
    labels = sorted(tuple(sorted(e)) for e in body.edges)
    sign = Random(1731).getrandbits(61)
    graphs, comparisons, equation_spaces, words = [], [], [], []
    for cut in (((0, 10), (5, 15)), ((0, 15), (5, 10))):
        graph = body.copy()
        graph.add_edges_from(cut)
        assert nx.is_bipartite(graph)
        n, clauses, sites = compact_program(graph, flip=False)
        name_map = {n: n}
        for j, e in enumerate([*labels, *cut]):
            for k, old in enumerate(sites[e]):
                new = 2*j + k + 1
                name_map[old] = -new if (sign >> (new-1)) & 1 else new
        signed = tuple(tuple(name_map[abs(v)] * (1 if v > 0 else -1) for v in row) for row in clauses)
        formula = ForkFormula(tuple(range(1, n+1)), signed)
        _, _, eq, holes = read_domains(formula)
        record = {}
        solution = flow_fork_assignment(formula, record)
        assert record["classes"] == 29 and record["blocks"] == (10, 10) and record["marked_ones"] > 0
        assert all(any(solution[abs(v)] == (v > 0) for v in row) for row in signed)
        graphs.append(graph)
        comparisons.append(Counter(tuple(sorted(h.items())) for h in holes))
        equation_spaces.append([(v << 1) | rhs for v, rhs in eq])
        words.append(solution)
    assert not nx.is_isomorphic(*graphs)
    left, right = equation_spaces
    assert len(basis(left)) == len(basis(right)) == len(basis(left+right)) == 38
    assert comparisons[0] == comparisons[1] and len(comparisons[0]) == 69
    assert words[0] == words[1]
    print("Nonisomorphic cubic presentations, common equation rank, signed planes and sites",
          len(graphs), len(basis(left)), len(comparisons[0]), len(words[0]), flush=True)


def signed_controls():
    rng = Random(133745)
    graph = joined_bipartite()
    n, body, _ = compact_program(graph)
    source = guarded_request_rings(n, body)
    raw = Counter(source.rows)
    labels = sorted({abs(v) for row in raw for v in row})
    gauges = []
    for _ in range(4):
        shuffled = labels.copy()
        rng.shuffle(shuffled)
        signed = {v: w*rng.choice((-1, 1)) for v, w in zip(labels, shuffled, strict=True)}
        counts = signed_rows(raw, signed)
        record = {}
        word = flow_fork_word(counts, record)
        assert all(any(word[abs(v)] == (v > 0) for v in row) for row in counts)
        assert record["classes"] == 17 and record["blocks"] == (6,6)
        gauges.append(record["marked_ones"])
    assert max(gauges) > 0

    formula = ForkFormula(tuple(range(1,n+1)), body)
    _, _, equations, holes = read_domains(formula)
    # Transport every direction by reversible elementary binary column operations and shift
    # every local false corner by the same random affine word. The receiver gets just the result.
    r = max(v.bit_length() for hole in holes for v in hole)
    for _ in range(48):
        moves = [rng.sample(range(r), 2) for _ in range(3*r)]
        shift = rng.getrandbits(r)
        def change(v):
            for a, b in moves:
                v ^= ((v >> a) & 1) << b
            return v
        transported = [{change(v): bit ^ ((shift & change(v)).bit_count() & 1)
                        for v, bit in hole.items()} for hole in holes]
        rng.shuffle(transported)
        record = {}
        x = received_flow_solution((), transported, record)
        assert all(any(((v & x).bit_count() & 1) != bit for v, bit in hole.items())
                   for hole in transported)
        assert record["classes"] == 17 and record["blocks"] == (6,6)
    broken = [dict(h) for h in holes]
    first = broken[0]
    a, b = list(first)[:2]
    first[a] ^= 1
    first[a ^ b] ^= 1
    try:
        received_flow_solution(equations, broken)
    except ValueError:
        pass
    else:
        raise AssertionError("the incompatible marked corners shared an origin")

    for g in (nx.complete_graph(4), nx.petersen_graph()):
        count, records, _ = compact_program(g)
        try:
            flow_fork_assignment(ForkFormula(tuple(range(1, count+1)), records))
        except ValueError as exc:
            assert "not bipartite" in str(exc)
        else:
            raise AssertionError("a nonbipartite block passed the bipartite recognition test")
    print("Native site gauges, nonzero marked directions and arbitrary sheet presentations",
          gauges, 48, flush=True)



def one_hole_per_edge_gap():
    """Cut equalities create a fixed old gap with one forbidden corner on each edge."""
    def vertex_cost(x, a, b):
        return sum(sum((value >> j) & 1 for value in (x, a, b)) != 2 for j in (0, 1))

    transition = {}
    for x, y in product(range(4), repeat=2):
        transition[x, y] = min(vertex_cost(x, a, b) + vertex_cost(y, a, b)
                               + int(a == 0) + int(b == 0) for a, b in product(range(4), repeat=2))
        assert (transition[x, y] == 0) == (x == y)
    prices = [sum(x == j for j, x in enumerate(values))
              + sum(transition[x, y] for x, y in zip(values, values[1:]))
              for values in product(range(4), repeat=4)]
    assert min(prices) == 1
    for groups in (1, 2, 5):
        graph = nx.MultiGraph()
        links = []
        for i in range(4*groups):
            a, b = 2*i, 2*i+1
            graph.add_edges_from(((a, b), (a, b)))
            nxt = (2*i+2) % (8*groups)
            graph.add_edge(b, nxt)
            links.append((*sorted((b, nxt)), 0))
        scopes = []
        rings = None
        for frustrated in (False, True):
            marks = {edge: (i % 4 if frustrated else 0) for i, edge in enumerate(links)}
            n, body, names = compact_program(graph, flip=False, link_corners=marks)
            coloring = supplied_flow(graph, names, n, flip=False)
            encoding = guarded_request_rings(n, body)
            if rings is None:
                rings = encoding.rings
            else:
                encoding = binary_ring_reprint(encoding.original, allow_repeated_sites=True, ring_orders=rings)
            direct = encoding.extend({**dict.fromkeys(range(1, n+1), 1),
                                      **{n+v: bit for v, bit in coloring.items()}})
            loss = sum(not any(direct[abs(v)] == (v > 0) for v in row) for row in encoding.rows)
            assert loss == (groups if frustrated else 0) and len(encoding.rows) == 30*(160*groups+2)
            scopes.append(Counter(tuple(sorted(map(abs, row))) for row in encoding.rows))
            if not frustrated:
                record = {}
                word = flow_fork_word(Counter(encoding.rows), record)
                assert all(any(word[abs(v)] == (v > 0) for v in row) for row in encoding.rows)
                assert record["classes"] == 8*groups+1 and record["blocks"] == (1,)*(4*groups)
            else:
                raw = read_domains(ForkFormula(tuple(range(1, n+1)), body))
                assert raw is not None
                _, _, eq, holes = raw
                try:
                    received_flow_solution(eq, holes)
                except ValueError as exc:
                    assert "marked corners disagree" in str(exc)
                else:
                    raise AssertionError("the four incompatible link planes shared a signed origin")
        assert scopes[0] == scopes[1]
        print("One corner at every edge, actual old rows, attained YES and NO minima",
              30*(160*groups+2), 0, groups, flush=True)


def gap_and_calibration():
    # Any zero-descent cyclic bit word is constant. On three constant rings exactly
    # one of the eight frustrated literal patterns fails, independent of the padding bit.
    for start in range(8):
        for mask in range(256):
            bits = [(mask >> ((start+j) % 8)) & 1 for j in range(8)]
            descents = sum(a > b for a, b in zip(bits, bits[1:]+bits[:1]))
            assert (descents == 0) == (len(set(bits)) == 1)
    packets = [literal_row((1, 2, 3), h) for h in range(8)]
    assert all(sum(not any(bits[abs(v)-1] == (v > 0) for v in row) for row in packets) == 1
               for bits in product((0, 1), repeat=3))
    for graph in (nx.complete_bipartite_graph(3, 3), nx.cubical_graph()):
        n, _, sites = compact_program(graph)
        coloring = supplied_flow(graph, sites, n, flip=True)
        marked = tuple(e for e, (a,b) in sites.items() if not coloring[a] and coloring[b])
        t = len(marked)
        assert 2*t == len(graph)
        common = []
        ring_order = None
        for frustrated in (False, True):
            mixed, body, sites = compact_program(graph, marked=marked, frustrated=frustrated)
            actual = supplied_flow(graph, sites, mixed, flip=True)
            encoding = guarded_request_rings(mixed, body)
            if ring_order is None:
                ring_order = encoding.rings
            else:
                encoding = binary_ring_reprint(encoding.original, allow_repeated_sites=True,
                                               ring_orders=ring_order)
            assert len(encoding.rows) == 30*(23*len(graph)+2)
            raw = encoding.extend({**dict.fromkeys(range(1,mixed+1),1),
                                   **{mixed+v: bit for v,bit in actual.items()}})
            computed = sum(not any(raw[abs(v)] == (v > 0) for v in row) for row in encoding.rows)
            assert computed == (t if frustrated else 0)
            common.append(Counter(tuple(sorted(abs(v) for v in row)) for row in encoding.rows))
            data = read_domains(fork_formula(BinaryLowSource(Counter(encoding.rows))))
            if frustrated:
                assert data is None
            else:
                word = flow_fork_word(Counter(encoding.rows))
                assert all(any(word[abs(v)] == (v > 0) for v in row) for row in encoding.rows)
        assert common[0] == common[1]
        print("Matched proper sources, rows, YES and NO optimum", len(graph), 30*(23*len(graph)+2),
              0, t, flush=True)
    eps = Fraction(1, 2**40)
    mu = Fraction(405989817103029675, 2**57)
    penalty = Fraction(672210690907149225, 2**57)
    distortion = 3*eps + 5*eps/(1-eps)
    def lower(u):
        return (1-eps)*(mu-penalty*Fraction(2899,2900)**u-Fraction(15,2**26)-915*distortion)
    assert lower(20056) < Fraction(45, 16) < lower(20057)
    print("Full-weight fixed-basis repetition crossing", 20057, flush=True)


def calibrated(folder, seed, repeats):
    n, body, _ = compact_program(theta_graph())
    encoded = guarded_request_rings(n, body)
    def centers(counts):
        return {"partial basis": priced_fork_word(counts, 1, fixed_basis=True), "flow": flow_fork_word(counts)}
    emit_comparison(folder, encoded, centers, "flow", "two-flow", seed, repeats, donor_label="partial basis")


def collision_prints(folder):
    n, body, _ = compact_program(joined_theta())
    source = guarded_request_rings(n, body)
    frames, measurements, indices = triangle_inventory(source.rows, 741)
    ordinary = ordinary_rows(tuple(enumerate(frames)))
    for decorated in (False, True):
        name = "two-flow-cut-" + ("decorated" if decorated else "bare") + ".rows"
        path = folder / name
        printed = signed_print(ordinary, decorated)
        with path.open("wb") as stream:
            for row in printed:
                stream.write(ROW.pack(*row))
        print("Glued theta scopes", name, measurements, indices, len(printed), file_digest(path), flush=True)


def receive(path, method):
    rows = tuple(ROW.iter_unpack(path.read_bytes()))
    names = {abs(v) for row in rows for v in row}
    digest = file_digest(path)
    if path.name in RAW_FILES:
        assert (len(rows), len(names), digest) == RAW_FILES[path.name]
    calibrated_file = path.name in ("two-flow-bare.rows", "two-flow-decorated.rows")
    print("Received", path.name, len(rows), len(names), digest, flush=True)
    if method == "collision":
        received = []

        def acquire(counts):
            record = {}
            word = flow_fork_word(counts, record)
            received.append((len(counts), record))
            return word

        result = numbered_triangle_services(rows, acquire)
        assert tuple(native_score(rows, names, x) for x in result.words) == result.costs == (0, 0)
        assert received and all(n == 2340 and r["classes"] == 5 and r["blocks"] == (1, 1)
                                for n, r in received)
        print("Raw articulation backtrace", received, result.costs, flush=True)
        return
    if method == "controls":
        record, _ = record_from_native(rows)
        cutoff = Fraction(45*len(record.stars), 16)
        if calibrated_file:
            assert cutoff == Fraction(35235, 4)
        del record
        def examine(counts):
            source = BinaryLowSource(counts)
            trace = {}
            assert source.cost(flow_fork_word(counts, trace)) == 0
            _, _, _, holes = read_domains(fork_formula(source))
            d = len(normal_dictionary(holes, 2)) - len(greedy_basis(holes))
            print("Actual marked planes and excess", trace, d, "cutoff", cutoff, flush=True)
            assert d == 2 and trace["classes"] == 3
            return None
        for chart in numbered_occurrence_comparisons(rows, additional_centers={"examine": examine}):
            for label, pair in chart.readouts.items():
                actual = tuple(native_score(rows, names, x) for x, _ in pair)
                assert actual == tuple(p for _, p in pair)
                if calibrated_file and label in ("weighted", "distinct"):
                    assert actual == (11162, 11162)
                print("Earlier measured words", chart.length, label, actual, flush=True)
            del chart
        return
    readers = {"bank": lambda: numbered_bank_pair(rows),
               "flow": lambda: flow_fork_numbered_pair(rows, 4),
               "minimum": lambda: dependent_fork_numbered_pair(rows, 4),
               "fixed": lambda: dependent_fork_numbered_pair(rows, 4, fixed_basis=True),
               "common": lambda: flat_fork_numbered_pair(rows, 4),
               "two extras": lambda: dependent_fork_numbered_pair(rows, 4, 2)}
    pair = readers[method]()
    actual = tuple(native_score(rows, names, x) for x in pair.words)
    assert actual == pair.costs
    if calibrated_file:
        expected = {"flow": 0, "fixed": 11136, "minimum": 17429, "common": 17429,
                    "two extras": 0, "bank": 178}
        assert actual == (expected[method],)*2
    elif method == "flow":
        assert actual == (0, 0)
    print("Native words", method, getattr(pair, "method", "signed banks"), actual, flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "--emit":
        calibrated(Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == "--emit-cut":
        collision_prints(Path(sys.argv[2]))
    elif len(sys.argv) == 4 and sys.argv[1] == "--receive":
        receive(Path(sys.argv[2]), sys.argv[3])
    else:
        source_controls()
        signed_controls()
        indistinguishable_graphs()
        gap_and_calibration()
        one_hole_per_edge_gap()
