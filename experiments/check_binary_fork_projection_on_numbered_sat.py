"""Check a signed fork projection on the two-link service graphs and both native printers."""

from collections import Counter, defaultdict
from itertools import combinations, islice, product
from math import prod
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile

import networkx as nx

from binary_low_services_on_numbered_sat import BinaryLowSource, binary_low_old_word
from binary_fork_projection_on_numbered_sat import fork_formula, projected_numbered_pair, projected_service_word
from check_articulation_service_words_on_binary_low_sat import (
    fork_holes, scope_rules, sign_against_safe_matching,
)
from check_binary_low_services_on_signed_sat_covers import literal_loss, make_rows
from check_disjoint_paths_and_words_on_mixed_sat_service_expanders import ramanujan_samples
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW, file_digest, native_score
from check_sat_loss_at_five_row_junctions import print_native
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from matched_components_at_the_clause_cutoff import maximum_matching
from matching_certificates_on_bipartite_sat_service_blocks import active_graph, shore_matching_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from reading_union_labels_on_punctured_folded_sat_scopes import overlap_numbered_word
from reframing_safe_matching_on_two_signed_sat_regions import matching_frame
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from separating_mixed_services_on_numbered_sat import (
    minimum_service_separator, separated_numbered_pair, separated_service_word,
)
from setting_matched_sites_last_on_numbered_folded_sat import matching_last_old_word


def two_link_rows(base, *, exact_one=False, numbering_seed=None):
    """Build a source from the supplied cubic base. Only the producer uses this decomposition."""
    graph = nx.convert_node_labels_to_integers(base, ordering="sorted")
    if not nx.is_biconnected(graph) or set(dict(graph.degree()).values()) != {3}:
        raise ValueError("expected a biconnected simple cubic graph")
    n = len(graph)
    split = list(graph.edges)[:n]
    for i, (a, b) in enumerate(split):
        graph.remove_edge(a, b)
        graph.add_edges_from(((a, n+i), (n+i, b)))
    singleton = {}
    for i in range(0, n, 2):
        a, b, c, d = range(2*n + 2*i, 2*n + 2*i + 4)
        graph.add_edges_from(((a,c), (a,d), (b,c), (b,d), (c,d), (n+i,a), (n+i+1,b)))
        singleton.update({a: n+i, b: n+i+1, c: d, d: c})

    edges = list(graph.edges)
    augmented = graph.copy()
    augmented.add_edges_from((-1, v) for v in graph)
    orientation = set(nx.eulerian_circuit(augmented))
    incoming, neighbors = defaultdict(list), defaultdict(list)
    for a, b in edges:
        incoming[a].append((b, a) in orientation)
        incoming[b].append((a, b) in orientation)
        neighbors[a].append(b)
        neighbors[b].append(a)
    holes = {}
    for high, bits in incoming.items():
        assert sum(bits) in (1, 2)
        if high < 2*n:
            holes[high] = (0, 1, 7)
        else:
            slot = bits.index(sum(bits) == 1) if exact_one else neighbors[high].index(singleton[high])
            holes[high] = fork_holes(slot)
    rows = make_rows(scope_rules(edges, holes))
    if numbering_seed is not None:
        names = sorted({abs(v) for row in rows for v in row})
        permuted = names.copy()
        Random(numbering_seed).shuffle(permuted)
        rename = dict(zip(names, permuted, strict=True))
        rows = [tuple(rename[abs(v)] if v > 0 else -rename[-v] for v in row) for row in rows]
    return sign_against_safe_matching(rows)


def matching_deficit(source):
    choices = {low: [(h, j) for h, p in ends for j, slot in enumerate(source.highs[h].slots)
                     if p & slot] for low, ends in source.ends.items()}
    matching, _ = maximum_matching(source.lows, choices)
    return len(source.lows) - len(matching)


def graph_check(base):
    r = len(base)//2
    rows = two_link_rows(base)
    model = BinaryLowSource(Counter(rows))
    graph = active_graph(model)
    assert len(rows) == len(set(rows)) == 60*r
    assert set(Counter(abs(v) for row in rows for v in row).values()) == {5}
    assert nx.is_biconnected(graph) and not nx.is_bipartite(graph)
    assert len(model.forks) == len(model.ternary) == 4*r
    assert matching_deficit(model) == literal_loss(rows, model.match({})) == r
    formula = fork_formula(model)
    assert len(formula.variables) == 4*r and len(formula.clauses) == 5*r
    assert all(len(row) == 2 for row in formula.clauses)
    assert {lit > 0 for row in formula.clauses for lit in row} == {True, False}
    assert literal_loss(rows, projected_service_word(rows)) == 0
    named = nx.Graph()
    named.add_edges_from(tuple(map(abs, row)) for row in formula.clauses)
    for cell in nx.connected_components(named):
        clauses = [row for row in formula.clauses if abs(row[0]) in cell]
        assert len(cell) == 4 and len(clauses) == 5
        accepted = exact = 0
        for vector in product((0,1), repeat=len(cell)):
            bits = dict(zip(sorted(cell), vector, strict=True))
            served = [sum(bits[abs(lit)] == (lit > 0) for lit in row) for row in clauses]
            accepted += min(served) > 0
            exact += all(n == 1 for n in served)
        assert accepted == 3 and exact == 0
    try:
        matching_frame(Counter(rows))
    except ValueError:
        pass
    else:
        raise AssertionError("the exact-one matching frame accepted a frustrated fork cell")
    positive = two_link_rows(base, exact_one=True)
    assert literal_loss(positive, matching_frame(Counter(positive)).word) == 0
    assert shore_matching_word(rows) is None
    options = {h: table.maximal for h, table in model.highs.items()}
    cut = minimum_service_separator(model.ends, options)
    assert prod(len(options[h]) for h in cut) == 2**(2*r)
    if 2**(2*r-1) > len(model.lows) + 1:
        try:
            separated_service_word(rows)
        except ValueError as error:
            assert "minimum separator enumeration" in str(error)
        else:
            raise AssertionError("separator searched beyond its parent-pinned budget")
    return len(rows), r, len(model.lows) + 1, 2**(2*r-1)


def mask_checks(rows):
    """Compare every fork vector to direct enumeration of all maximal service masks."""
    model = BinaryLowSource(Counter(rows))
    highs = tuple(h for h, table in model.highs.items() if len(table.maximal) > 1)
    pins_list = [{}] + [{h: mask} for h in highs for mask in model.highs[h].maximal]
    feasible = []
    for values in product(*(model.highs[h].maximal for h in highs)):
        masks = {h: t.maximal[0] for h, t in model.highs.items()}
        masks.update(zip(highs, values, strict=True))
        if all(any(masks[h] & p for h,p in ends) for ends in model.ends.values()):
            feasible.append(masks)
    comparisons = solves = 0
    for pins in pins_list:
        formula = fork_formula(model, pins)
        completions = {tuple(m[h] for h in formula.variables) for m in feasible
                       if all(m[h] == mask for h, mask in pins.items())}
        for vector in product((0, 1), repeat=len(formula.variables)):
            masks = tuple(model.highs[h].maximal[b] for h,b in zip(formula.variables, vector, strict=True))
            accepts = all(any(vector[abs(lit)-1] == (lit > 0) for lit in row) for row in formula.clauses)
            assert accepts == (masks in completions)
            comparisons += 1
        if all(len(row) <= 2 for row in formula.clauses):
            word = projected_service_word(rows, pins)
            assert (word is not None) == bool(completions)
            if word is not None:
                assert literal_loss(rows, word) == 0
                for h, mask in pins.items():
                    corner = sum(word[v] << j for j, v in enumerate(h))
                    assert corner == model.highs[h].witnesses[mask]
            solves += 1
    return comparisons, solves


def small_checks():
    rng = Random(702134)
    holes = tuple(combinations(range(8), 3))
    kinds = []
    totals = [0, 0]
    # Distinct signed occurrences, common free ports, isolated trees and length-two cycles.
    shapes = [list(combinations(range(4), 2)), [(0,1),(0,1),(0,2),(1,3),(2,3),(2,3)]]
    for edges in shapes:
        for _ in range(90):
            rules = scope_rules(edges, {h: rng.choice(holes) for h in range(4)})
            rows = make_rows(rules, seed=rng.randrange(10**6))
            kinds.extend(map(len, fork_formula(BinaryLowSource(Counter(rows))).clauses))
            counts = mask_checks(rows)
            totals = [x+y for x,y in zip(totals, counts, strict=True)]

    # One three-choice high facing three distinct forks leaves a genuine ternary clause.
    model_rows = make_rows(scope_rules(shapes[0], {h: fork_holes(0) if h else (0,1,7) for h in range(4)}))
    source = BinaryLowSource(Counter(model_rows))
    formula = fork_formula(source)
    assert sorted(map(len, formula.clauses)) == [2, 2, 2, 3]
    try:
        projected_service_word(model_rows)
    except ValueError as error:
        assert "length greater than two" in str(error)
    else:
        raise AssertionError("a genuine ternary clause was dropped")
    assert 2 in kinds
    rows = two_link_rows(nx.cubical_graph())
    source = BinaryLowSource(Counter(rows))
    for ends in source.ends.values():
        if all(h in source.forks for h, _ in ends):
            pins = {h: next(m for m in source.highs[h].maximal if not m & p) for h,p in ends}
            if all(projected_service_word(rows, {h:m}) is not None for h,m in pins.items()):
                assert () in fork_formula(source, pins).clauses
                assert projected_service_word(rows, pins) is None
                return tuple(totals), tuple(pins.items())
    raise AssertionError("no individually feasible conflicting pair of signed pins was tested")


def emit(folder):
    old = two_link_rows(nx.cubical_graph(), numbering_seed=1)
    frames, checks, indices = triangle_inventory(old, 810723)
    lift = SocketLift(frames, 5, 10, Random(63924), by_sign=True)
    raw = ordinary_rows(tuple(lift.materialize()))
    rng = Random(71720)
    switches = {v for v in sorted({abs(v) for row in raw for v in row}) if rng.randrange(2)}
    raw = [tuple(-v if abs(v) in switches else v for v in row) for row in raw]
    for decorated in (False, True):
        blocks = print_native(raw, decorated)[2]
        rng = Random(35117 + int(decorated))
        printed = [tuple(rng.sample(row, 3)) for block in blocks for row in block]
        rng.shuffle(printed)
        path = folder / ("decorated.rows" if decorated else "bare.rows")
        with path.open("wb") as stream:
            for row in printed:
                stream.write(ROW.pack(*row))
        print("Emitted", len(raw), checks, indices, len(printed), file_digest(path), flush=True)


def receive(path):
    printed = tuple(ROW.iter_unpack(path.read_bytes()))
    names = {abs(v) for row in printed for v in row}
    result = projected_numbered_pair(printed, 4)
    prior = separated_numbered_pair(printed, 4)
    triangle = numbered_triangle_services(printed)
    last = numbered_triangle_services(printed, matching_last_old_word)
    for pair in (result, prior, triangle, last):
        assert pair is not None
        assert tuple(native_score(printed, names, w) for w in pair.words) == pair.costs
    assert result.costs == (0, 0) and result.block_length == 5
    assert prior.block_length == triangle.length == 5
    model = BinaryLowSource(triangle.clauses)
    assert len(model.forks) == len(model.ternary) == 16 and matching_deficit(model) == 4
    residual = fork_formula(model)
    assert len(residual.clauses) == 20 and all(len(row) == 2 for row in residual.clauses)
    assert shore_matching_word(triangle.clauses) is None
    try:
        matching_frame(triangle.clauses)
    except ValueError:
        pass
    else:
        raise AssertionError("the received signed clauses admitted the exact-one frame")
    full_word, cost = overlap_numbered_word(printed, 4, old_word=binary_low_old_word)
    assert native_score(printed, names, full_word) == cost
    raw, _ = record_from_native(printed)
    print("Received", file_digest(path), len(printed), len(names), len(raw.stars), result.block_length,
          "projection, separator, matched-last, overlap", result.costs, prior.costs, last.costs, cost,
          "recovered old losses", triangle.old_loss, last.old_loss, flush=True)


def small_suite():
    print("Exact fork assignments, binary solves and conflicting pins", small_checks(), flush=True)
    bases = [nx.complete_graph(4), nx.cubical_graph()]
    for neighbors in islice(ramanujan_samples(), 2):
        graph = nx.Graph()
        graph.add_edges_from((a, len(neighbors)+b) for a, row in enumerate(neighbors) for b in row)
        bases.append(graph)
    for graph in bases:
        print("Old rows, literal matching loss, budget, post-pin lower bound", graph_check(graph), flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--receive":
        receive(Path(sys.argv[2]))
    elif len(sys.argv) == 3 and sys.argv[1] == "--emit":
        emit(Path(sys.argv[2]))
    else:
        small_suite()
        with tempfile.TemporaryDirectory(prefix="pnp-fork-projection-") as name:
            folder = Path(name)
            emit(folder)
            for path in sorted(folder.glob("*.rows")):
                subprocess.run([sys.executable, "-B", __file__, "--receive", str(path)], check=True)
