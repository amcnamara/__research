"""Score signed flow-plane readers on true ternary records and complete numbered clause files."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import hashlib
import sys

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from binary_fork_projection_on_numbered_sat import ForkFormula, fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from binary_coordinates_of_unmarked_quaternary_lines import binary_sheet_coordinates
from check_duplicate_fork_requests_on_numbered_sat import signed_print
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW, file_digest, native_score
from css_regular_recognition import linear_solve
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from forest_phase_characters import basis
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from minimum_normal_coordinates_on_signed_fork_rings import (
    dependent_fork_numbered_pair, normal_dictionary, priced_fork_word, read_domains,
)
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from reading_cubic_flows_without_marked_vertex_planes import (
    four_colors, nonseparating_triple, unmarked_flow_assignment, unmarked_flow_numbered_pair,
    unmarked_flow_word, unmarked_flow_solution,
)
from recovering_cubic_flows_from_signed_fork_planes import flow_fork_assignment, flow_fork_numbered_pair
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings, ordered_ring_ports
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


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
            columns = set(binary_sheet_coordinates(holes).columns)
            detected = []
            for a,b,c in combinations(sorted(columns), 3):
                if a^b != c:
                    continue
                rest = columns-{a,b,c}
                rank = len(basis(rest))
                # Ordinary deletion in the cographic matroid. Check every nontrivial bipartition.
                plain_deletion = all(len(basis(part)) + len(basis(rest-set(part))) > rank
                                     for count in range(1, len(rest)) for part in combinations(rest, count))
                contraction = nonseparating_triple(columns, (a,b,c))
                assert contraction != plain_deletion
                detected.append(contraction)
            assert len(detected) == 7 and sum(detected) == 6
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


def complete_comparison():
    for side in (3, 5, 7, 9, 11):
        graph = nx.circular_ladder_graph(side)
        n, body, _, _, _ = scrambled_edges(graph, 7, sign="ones")
        enc = guarded_request_rings(n, body)
        counts, _, _, _ = ordered_ring_ports(enc)
        source = BinaryLowSource(counts)
        _, _, _, holes = read_domains(fork_formula(source))
        recovered = binary_sheet_coordinates(holes)
        assert 2*max(recovered.columns).bit_length() == 2*(side+1)
        excess = 2*len(graph)-2
        assert len(normal_dictionary(holes, excess)) == 2*len(graph.edges)
        assert not any(bit for hole in holes for bit in hole.values())
        actual = source.cost(unmarked_flow_word(counts))
        fixed = source.cost(priced_fork_word(counts, 1, fixed_basis=True))
        earlier = source.cost(distinct_or_safe_word(counts))
        assert actual == 0 and fixed == side and earlier >= n
        assert len(enc.rows) == 30*(2*n+len(body)) <= 30*(98*len(graph)+2)
        print("Odd prism, proper old clauses, dictionary excess, unmarked, partial and old request losses:",
              side, len(enc.rows), excess, actual, fixed, earlier, flush=True)
    eps = Fraction(1, 2**40)
    mu = Fraction(405989817103029675, 2**57)
    penalty = Fraction(672210690907149225, 2**57)
    distortion = 3*eps + 5*eps/(1-eps)
    target = (mu - Fraction(15, 2**26) - 915*distortion - Fraction(45,16)/(1-eps)) / penalty
    def strict(u):
        return target.denominator * 14774**u < target.numerator * 14775**u
    assert not strict(102199) and strict(102200)
    print("Full fine-weight partial-basis lower bound crosses 45/16 at u=102200.", flush=True)


def quartet_program(groups, frustrated):
    graph = nx.Graph()
    links = []
    colors = {}
    for i in range(4*groups):
        u,v,a,b = range(4*i,4*i+4)
        next_u = (4*i+4) % (16*groups)
        links.append(tuple(sorted((v,next_u))))
        for edge, color in (((a,b),1), ((u,a),2), ((v,b),2), ((u,b),3), ((v,a),3), ((v,next_u),1)):
            key = tuple(sorted(edge))
            colors[key] = color
            graph.add_edge(*key)
    assert not nx.is_bipartite(graph) and nx.check_planarity(graph)[0] and not list(nx.bridges(graph))
    edges = sorted(colors)
    m = len(edges)
    shared_pad = 3*m+1
    private = {edge: (j, shared_pad+j+1) for j, edge in enumerate(links)}
    n = shared_pad + len(links)
    body = []
    stars = defaultdict(list)
    assignment = dict.fromkeys(range(1, n+1), 0)
    rng = Random(31)
    for index, edge in enumerate(edges):
        a, b, helper = 2*index+1, 2*index+2, 2*m+index+1
        body.extend(literal_row((a,b,helper), h) for h in (1,2,4,7))
        # All three true edge colors are determined at generation only for the attainment check.
        true_color = colors[edge]
        assignment[a], assignment[b] = true_color & 1, true_color >> 1
        assignment[helper] = assignment[a] ^ assignment[b]
        j, pad = private.get(edge, (0, shared_pad))
        mark = j % 4 if frustrated else 0
        mark_bits = (mark & 1, mark >> 1, (mark & 1) ^ (mark >> 1))
        basis = rng.sample(range(3), 2)
        first, second = ((a,b,helper)[i] for i in basis)
        corner = mark_bits[basis[0]] | (mark_bits[basis[1]] << 1)
        body.extend(literal_row((first,second,pad), corner | (z << 2)) for z in (0,1))
        for vertex in edge:
            stars[vertex].append((a,b))
    for star in stars.values():
        for scope in zip(*star, strict=True):
            body.extend(literal_row(scope, h) for h in (1,2,4,7))
    return n, tuple(body), assignment


def check_matched_gap():
    transition = {}
    for first, second in product(range(4), repeat=2):
        # Edges ua, ub, va, vb, ab in the K4 with the port edge uv removed.
        transition[first, second] = min((first^p^q).bit_count() + (second^r^s).bit_count()
                                        + (p^r^t).bit_count() + (q^s^t).bit_count()
                                        + (p,q,r,s,t).count(0) for p,q,r,s,t in product(range(4), repeat=5))
    assert all(cost > 0 for (first,second), cost in transition.items() if first != second)
    assert all(transition[c,c] == 0 for c in (1,2,3))
    assert min(sum(x == i for i,x in enumerate(vals)) +
               sum(transition[a,b] for a,b in zip(vals, vals[1:]))
               for vals in product(range(4), repeat=4)) == 1
    for t in (1, 2, 5):
        first_rings = None
        scopes = []
        for frustrated in (False, True):
            n, body, source_word = quartet_program(t, frustrated)
            proper = guarded_request_rings(n, body)
            if first_rings is None:
                first_rings = proper.rings
            else:
                proper = binary_ring_reprint(proper.original, allow_repeated_sites=True, ring_orders=first_rings)
            word = proper.extend({**dict.fromkeys(range(1, n+1), 1),
                                  **{n+i: b for i,b in source_word.items()}})
            score = sum(not any(word[abs(v)] == (v > 0) for v in row) for row in proper.rows)
            assert len(proper.rows) == 30*(424*t+2) and score == (t if frustrated else 0)
            scopes.append(Counter(tuple(sorted(map(abs, row))) for row in proper.rows))
            if frustrated:
                _, _, eq, holes = read_domains(ForkFormula(tuple(range(1,n+1)), body))
                try:
                    unmarked_flow_solution(eq, holes)
                except ValueError as exc:
                    assert "incompatible marked corners" in str(exc)
                else:
                    raise AssertionError("four different corners on one link plane shared an origin")
            else:
                counts = Counter(proper.rows)
                acquired = unmarked_flow_word(counts)
                assert BinaryLowSource(counts).cost(acquired) == 0
        assert scopes[0] == scopes[1]
        print("Unmarked remote link quartet, proper row count and exact ordinary minima:",
              t, 30*(424*t+2), 0, t, flush=True)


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


def receive(path, method, output=None):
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
    digests = []
    for i, word in enumerate(pair.words):
        data = bytes(word[v] for v in ordered)
        digests.append(hashlib.sha256(data).hexdigest())
        if output is not None:
            (output / f"{path.stem}-{method}-{i}.bits").write_bytes(data)
    print("Verified", method, getattr(pair,"method","signed graph"), scores, digests, flush=True)


def compare_packed(path):
    """Replay each fork reader on the same numbered triangle layouts and certify its other branches."""
    from functools import partial
    from charged_quartet_cuts_on_expanding_sat_sources import numbered_primary_exteriors
    from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients
    from ordered_connected_words_from_weighted_signed_cuts import block_lengths
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative
    from reading_folded_sat_domains_after_support_erasing_trims import retained_primary_word
    from reading_forbidden_flats_between_signed_fork_cycles import flat_fork_word
    from reading_signed_sat_multiplicities_with_two_calibrated_banks import exterior_at_local_labels, read_packet
    from reading_union_labels_on_punctured_folded_sat_scopes import punctured_domain_relations
    from recovering_cubic_flows_from_signed_fork_planes import flow_fork_word

    wire = PackedNative(path)
    assert file_digest(path) == RAW_FILES[path.name][2] and len(wire.rows) == RAW_FILES[path.name][0]
    fits = {"unmarked": unmarked_flow_word, "fixed": partial(priced_fork_word, limit=1, fixed_basis=True),
            "minimum": partial(priced_fork_word, limit=1), "marked": flow_fork_word, "common": flat_fork_word}
    def optional(fit, counts):
        try:
            return fit(counts)
        except ValueError:
            return None
    def choose(fit, counts):
        word = optional(fit, counts)
        return distinct_or_safe_word(counts) if word is None else word
    pairs = wire.compare_triangle_words([partial(choose, f) for f in fits.values()], BinaryLowSource)
    stars = {s.pivot: wire.raw.rows[30*i:30*(i+1)] for i,s in enumerate(wire.raw.stars)}
    names = {abs(v) for _,a,b in wire.raw.rows for v in (a,b)}
    def pair_at(exterior):
        return tuple(wire.word(exterior, flip) for flip in (0,1))
    def score(pair):
        values = [cost for _,cost in pair]
        return max(values), sum(values)
    results = {label: tuple(zip(pair.words, pair.costs, strict=True)) for label,pair in zip(fits,pairs,strict=True)}
    constant = pair_at(dict.fromkeys(names, 0))
    for label,pair in results.items():
        results[label] = min((pair,constant), key=score)
    position = {v: i for i,v in enumerate(sorted(names | stars.keys()))}
    assert linear_solve((sum(1 << position[abs(v)] for v in row), 1 ^ (sum(v < 0 for v in row) % 2))
                        for row in wire.raw.rows) is None
    def no_primary(_):
        raise AssertionError("this fixture reached the complete signed-domain solver")
    read_relations = partial(punctured_domain_relations, repetitions=4)
    read_primary = partial(retained_primary_word, read_relations=read_relations, anchor_size=5)
    assert not list(numbered_primary_exteriors(wire.raw, names, no_primary, read_primary))
    def charts():
        yield {v: (v, 0) for v in names}
        for _, quotient in full_block_quotients(wire.raw, block_lengths(len(stars))):
            yield quotient.coordinates
    matched = 0
    for coordinates in charts():
        try:
            packet = read_packet(stars, coordinates)
        except ValueError:
            continue
        matched += 1
        for label, fit in fits.items():
            if score(results[label])[0] == 0:
                continue
            old = optional(fit, packet.counts)
            if old is not None:
                values = exterior_at_local_labels(packet, old)
                candidate = pair_at({v: values[coordinates[v][0]] ^ coordinates[v][1] for v in names})
                results[label] = min((results[label], candidate), key=score)
    if score(results["marked"])[0]:
        results["marked"] = min((results["minimum"],results["marked"]), key=score)
    expected = {"unmarked": 0, "fixed": 1, "minimum": 119, "marked": 119, "common": 119}
    assert matched == 0
    for label,pair in results.items():
        costs = tuple(w.score(wire.rows) for w,_ in pair)
        assert costs == tuple(c for _,c in pair) == (expected[label],)*2
        print("Packed complete", path.name, label, costs, "calibrated charts", matched, flush=True)


def compare_bank_files(paths):
    """Use the bank reader's public quotient order and complete each selected word on both printers."""
    import numpy as np
    from bank_conflicts_on_received_numbered_sat_stars import fit_bank_conflicts, pooled_trials
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative

    files = [PackedNative(path) for path in paths]
    for path, wire in zip(paths, files, strict=True):
        assert file_digest(path) == RAW_FILES[path.name][2]
        assert np.array_equal(files[0].ordinary, wire.ordinary)
    source = files[0].raw
    stars = {s.pivot: source.rows[30*i:30*(i+1)] for i,s in enumerate(source.stars)}
    names = {abs(v) for _,a,b in source.rows for v in (a,b)}
    def candidates():
        for length,coords,factors in pooled_trials(source, stars):
            fit = fit_bank_conflicts(factors)
            if fit is not None:
                yield length, {v: fit.word[coords[v][0]] ^ coords[v][1] for v in names}
        yield None, dict.fromkeys(names, 0)
    best = None
    for length,exterior in candidates():
        pairs = [tuple(wire.word(exterior, flip) for flip in (0,1)) for wire in files]
        costs = [tuple(c for _,c in pair) for pair in pairs]
        assert len(set(costs)) == 1
        key = max(costs[0]), sum(costs[0])
        if best is None or key < best[0]:
            best = key, length, pairs
        if not key[0]:
            break
    _, length, pairs = best
    for path,wire,pair in zip(paths,files,pairs,strict=True):
        costs = tuple(w.score(wire.rows) for w,_ in pair)
        assert costs == tuple(c for _,c in pair) == (1045, 1045) and length == 1
        print("Full prior bank", path.name, length, costs, flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--emit":
        emit(Path(sys.argv[2]))
    elif len(sys.argv) == 4 and sys.argv[1] == "--receive":
        receive(Path(sys.argv[2]),sys.argv[3])
    elif len(sys.argv) == 5 and sys.argv[1] == "--save-words":
        receive(Path(sys.argv[2]),sys.argv[3],Path(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == "--graphic":
        graphic_control(sys.argv[2])
    elif len(sys.argv) == 3 and sys.argv[1] == "--compare-packed":
        compare_packed(Path(sys.argv[2]))
    elif len(sys.argv) >= 3 and sys.argv[1] == "--compare-banks":
        compare_bank_files(tuple(map(Path, sys.argv[2:])))
    else:
        test_graphs()
        complete_comparison()
        check_matched_gap()
