"""Score signed flow-plane readers on true ternary records and complete numbered clause files."""

from collections import defaultdict
from itertools import combinations, permutations
from pathlib import Path
from random import Random
import hashlib
import sys

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from binary_fork_projection_on_numbered_sat import ForkFormula
from binary_low_services_on_numbered_sat import BinaryLowSource
from binary_coordinates_of_unmarked_quaternary_lines import binary_sheet_coordinates
from check_duplicate_fork_requests_on_numbered_sat import signed_print
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW, file_digest, native_score
from css_regular_recognition import linear_solve
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from minimum_normal_coordinates_on_signed_fork_rings import dependent_fork_numbered_pair, read_domains
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from reading_cubic_flows_without_marked_vertex_planes import (
    four_colors, unmarked_flow_assignment, unmarked_flow_numbered_pair, unmarked_flow_word, unmarked_flow_solution,
)
from recovering_cubic_flows_from_signed_fork_planes import flow_fork_assignment, flow_fork_numbered_pair
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings


RAW_FILES = {
    "unmarked-prism-bare.rows": (3611520, 2081377, "abb06655b0fdf764f460acbef9929ae2513c38b77a361f2ae3fc17b5bd52a882"),
    "unmarked-prism-decorated.rows": (4752000, 2651617, "ee0e0d6768ee8e15081d96e2771905b40840e90aabb6040cfa18998f40144c8b"),
}


def scrambled_edges(graph, seed, *, mix_checks=True, sign="random"):
    """Give each edge a separate coordinate permutation. Only its one forbidden point survives."""
    rng = Random(seed)
    edges = sorted(tuple(sorted(e)) for e in graph.edges)
    pad = 2*len(edges)+1
    n = pad
    body = []
    stars = defaultdict(set)
    frames = []
    checks = []
    def parity(scope):
        body.extend(literal_row(scope,h) for h in (1,2,4,7))

    for index, (u,v) in enumerate(edges):
        a, b = 2*index+1, 2*index+2
        frame = rng.choice(tuple(permutations(range(3))))[:2]
        frames.append(frame)
        local = [a,b]
        if 2 in frame:
            n += 1
            parity((a,b,n))
            local.append(n)
        left, right = (local[i] for i in frame)
        body.extend(literal_row((left,right,pad), h << 2) for h in (0,1))
        stars[u].add(index)
        stars[v].add(index)

    vertices = sorted(graph)
    for start in range(0, len(vertices), 3):
        group = [stars[v] for v in vertices[start:start+3]]
        if mix_checks and len(group) == 3:
            a,b,c = group
            group = [a ^ b, b ^ c, a ^ b ^ c]
        checks.extend(group)

    for sheet in (0,1):
        for edge_set in checks:
            terms = [2*j+sheet+1 for j in sorted(edge_set)]
            if not terms:
                continue
            if len(terms) == 2:
                body.extend(literal_row((*terms,pad), h | (z<<2)) for h in (1,2) for z in (0,1))
                continue
            if len(terms) < 3:
                raise ValueError("the fixture graph has a bridge")
            while len(terms) > 3:
                n += 1
                parity((terms[0],terms[1],n))
                terms = [n, *terms[2:]]
            parity(terms)

    shift = (1 << n)-1 if sign == "ones" else rng.getrandbits(n)
    rows = tuple(tuple(-v if (shift >> (abs(v)-1)) & 1 else v for v in row) for row in body)
    return n, rows, frames, stars, checks


def test_graphs():
    totals = []
    for graph in (nx.complete_graph(4), nx.circular_ladder_graph(3), nx.circular_ladder_graph(7),
                  nx.cubical_graph(), nx.dodecahedral_graph(), nx.petersen_graph()):
        n, rows, frames, stars, checks = scrambled_edges(graph, 7)
        formula = ForkFormula(tuple(range(1,n+1)),rows)
        data = read_domains(formula)
        assert data is not None
        _, _, equations, holes = data
        assert len({v for h in holes for v in h}) == 3*len(graph.edges) == 3*len(holes)
        if len(graph) == 6:
            assert len(set(frames)) == 6
            three = {tuple(sorted(r)) for r in checks if len(r) == 3}
            assert len(three) == 1 and three.isdisjoint(tuple(sorted(s)) for s in stars.values())
        try:
            flow_fork_assignment(formula)
        except ValueError as exc:
            assert "one private sum" in str(exc)
        else:
            raise AssertionError("the reader requiring marked vertex planes accepted disjoint planes")
        record = {}
        if nx.is_isomorphic(graph, nx.petersen_graph()):
            try:
                unmarked_flow_solution(equations, holes, record)
            except ValueError as exc:
                assert "not planar" in str(exc)
            else:
                raise AssertionError("the nonplanar Petersen block was accepted")
        else:
            bits = unmarked_flow_assignment(formula, record)
            assert all(any(bits[abs(v)] == (v > 0) for v in row) for row in rows)
            assert record["stars"] == len(graph)
        totals.append((len(graph), len(rows), len(set(frames)), record))
    print("Unmarked compact clause counts, different frames and acquired cuts", totals, flush=True)

    joined = nx.disjoint_union(nx.complete_graph(4), nx.complete_graph(4))
    joined.remove_edges_from(((0, 1), (4, 5)))
    joined.add_edges_from(((0, 4), (1, 5)))
    n, rows, _, _, _ = scrambled_edges(joined, 19)
    record = {}
    bits = unmarked_flow_assignment(ForkFormula(tuple(range(1, n+1)), rows), record)
    assert all(any(bits[abs(v)] == (v > 0) for v in row) for row in rows)
    assert record["classes"] == 11 and record["planar_blocks"] == 2 and record["stars"] == 8
    dual = nx.from_graph6_bytes(b"UKai@@_?BDcGW??EKCUcqHP?K?C_?a@OBt?WjAT?")
    record = dict(largest_core=0, kempe_changes=0)
    assert nx.check_planarity(dual)[0]
    palette = four_colors(dual, record)
    assert record == dict(largest_core=0, kempe_changes=1)
    assert all(palette[u] != palette[v] for u, v in dual.edges)

    base = nx.icosahedral_graph()
    large = nx.Graph()
    mid = {tuple(sorted(e)): i for i, e in enumerate(base.edges, len(base))}
    for (u, v), w in mid.items():
        large.add_edges_from(((u, w), (w, v)))
    for u,v,w in combinations(sorted(base), 3):
        edges = ((u,v),(u,w),(v,w))
        if all(e in mid for e in edges):
            large.add_edges_from(combinations((mid[e] for e in edges), 2))
    assert len(large) == 42 and min(dict(large.degree()).values()) == 5 and nx.check_planarity(large)[0]
    try:
        four_colors(large, record)
    except ValueError as exc:
        assert "5-core" in str(exc)
    else:
        raise AssertionError("a 42-vertex 5-core exceeded the implemented color budget")
    print("Colored both merged K4 factors and a 22-site triangulation with one Kempe interchange; "
          "the 42-site minimum-degree-five case exceeded the implemented enumeration cap.", flush=True)


def graphic_control(executable):
    for graph in (nx.complete_graph(4), nx.circular_ladder_graph(3), nx.dodecahedral_graph()):
        n, rows, _, _, _ = scrambled_edges(graph, 7)
        _, _, equations, holes = read_domains(ForkFormula(tuple(range(1, n+1)), rows))
        sheets = binary_sheet_coordinates(holes)
        rank = max(sheets.columns).bit_length()
        edges = graphic_edges(sheets.columns, rank, recognizer=executable, force_recognition=True)
        assert edges is not None
        dual = nx.Graph(edges)
        assert nx.check_planarity(dual)[0]
        palette = four_colors(dual, dict(largest_core=0, kempe_changes=0))
        marks = {h: bit for hole in holes for h, bit in hole.items()}
        requirements = list(equations)
        for (u, v), (a, b) in zip(edges, sheets.rays, strict=True):
            value = palette[u] ^ palette[v]
            assert value
            requirements.extend(((a, marks[a] ^ (value & 1)), (b, marks[b] ^ (value >> 1))))
        word = linear_solve(requirements)
        assert word is not None
        assert all(any((word & ray).bit_count() % 2 != bit for ray, bit in hole.items()) for hole in holes)
        print("Labelled CMR graphic realization after sheet acquisition, rank, edges, dual sites:",
              rank, len(edges), len(dual), flush=True)


def old_print():
    n, rows, _, _, _ = scrambled_edges(nx.circular_ladder_graph(3), 7)
    return guarded_request_rings(n, rows)


def emit(folder):
    source = old_print()
    frames, measurements, indices = triangle_inventory(source.rows, 317)
    ordinary = ordinary_rows(tuple(enumerate(frames)))
    print("Unmarked prism, proper old rows, measurements, indices, pivots",
          len(source.rows), measurements, indices, len(frames), flush=True)
    for decorated in (False,True):
        path = folder / ("unmarked-prism-" + ("decorated" if decorated else "bare") + ".rows")
        printed = signed_print(ordinary, decorated)
        with path.open("wb") as stream:
            for row in printed:
                stream.write(ROW.pack(*row))
        print("Emitted", path.name, len(printed), file_digest(path), flush=True)
        del printed


def receive(path, method):
    rows = tuple(ROW.iter_unpack(path.read_bytes()))
    names = {abs(v) for row in rows for v in row}
    description = (len(rows), len(names), file_digest(path))
    assert description == RAW_FILES[path.name]
    print("Received", path.name, *description, flush=True)
    if method == "geometry":
        def fit(counts):
            record = {}
            word = unmarked_flow_word(counts, record)
            assert record["classes"] == 9 and record["separating"] == 1 and record["stars"] == 6
            assert BinaryLowSource(counts).cost(word) == 0
            print("Recovered", len(counts), record, flush=True)
            return word
        pair = numbered_triangle_services(rows, fit)
    else:
        readers = {"unmarked": lambda: unmarked_flow_numbered_pair(rows,4),
                   "marked": lambda: flow_fork_numbered_pair(rows,4),
                   "fixed": lambda: dependent_fork_numbered_pair(rows,4,fixed_basis=True),
                   "minimum": lambda: dependent_fork_numbered_pair(rows,4),
                   "bank": lambda: numbered_bank_pair(rows)}
        pair = readers[method]()
    scores = tuple(native_score(rows, names, word) for word in pair.words)
    assert scores == pair.costs
    if method in ("unmarked", "geometry"):
        assert scores == (0,0)
    ordered = sorted(names)
    digests = tuple(hashlib.sha256(bytes(w[v] for v in ordered)).hexdigest() for w in pair.words)
    print("Verified", method, getattr(pair,"method","signed graph"), scores, digests, flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--emit":
        emit(Path(sys.argv[2]))
    elif len(sys.argv) == 4 and sys.argv[1] == "--receive":
        receive(Path(sys.argv[2]),sys.argv[3])
    elif len(sys.argv) == 3 and sys.argv[1] == "--graphic":
        graphic_control(sys.argv[2])
    else:
        test_graphs()
