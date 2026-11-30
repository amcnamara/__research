"""Independently check separator prices, pinned low edges and both literal SAT encodings."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile

import networkx as nx

from anonymous_signed_banks_on_the_full_socket_print import packet_autarky
from articulation_service_words_on_binary_low_sat import block_service_word, service_slots
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_articulation_service_words_on_binary_low_sat import fork_holes, scope_rules, sign_against_safe_matching
from check_binary_low_services_on_signed_sat_covers import literal_loss, make_rows
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW, file_digest
from check_sat_loss_at_five_row_junctions import print_native
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import balanced_fallback
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from separating_mixed_services_on_numbered_sat import (
    mask_capacities, minimum_service_separator, separated_numbered_pair, separated_service_word, solve_with_pins,
)


def joined_grids(side):
    """Two pairs of cycles with horizontal and vertical orders, joined by four independent edges."""
    coords = list(product(range(side), repeat=2))
    cut = set(coords[:2])
    graph = nx.Graph()
    for bank in (0, 1):
        for layer, order in enumerate((coords, sorted(coords, key=lambda p: p[::-1]))):
            nx.add_cycle(graph, [(bank, layer, i, j) for i, j in order])
        graph.add_edges_from(((bank, 0, i, j), (bank, 1, i, j)) for i, j in coords if (i, j) not in cut)
    graph.add_edges_from(((0, layer, i, j), (1, layer, i, j)) for i, j in sorted(cut) for layer in (0, 1))
    assert set(dict(graph.degree()).values()) == {3} and nx.is_biconnected(graph)
    edges = list(graph.edges)
    # Every high can serve the one or two incoming edges of a balanced orientation.
    augmented = graph.copy()
    augmented.add_edges_from(("auxiliary", v) for v in graph)
    oriented = set(nx.eulerian_circuit(augmented))
    incoming = defaultdict(list)
    for a, b in edges:
        incoming[a].append((b, a) in oriented)
        incoming[b].append((a, b) in oriented)
    holes = {}
    for v, bits in incoming.items():
        assert sum(bits) in (1, 2)
        holes[v] = fork_holes(bits.index(sum(bits) == 1)) if v[0] == 0 else (0, 1, 7)
    return sign_against_safe_matching(make_rows(scope_rules(edges, holes)))


def service_graph(ends, options):
    graph = nx.Graph()
    graph.add_nodes_from(options)
    graph.add_edges_from((a, b) for (a, _), (b, _) in ends.values())
    return graph


def brute_cuts(ends, options):
    graph = service_graph(ends, options)
    names = list(options)
    best_size, best_price = len(names), 3**len(names)
    for size in range(1 + len(names)):
        for removed in combinations(names, size):
            nodes = set(names).difference(removed)
            for group in nx.connected_components(graph.subgraph(nodes)):
                if any(service_slots(options[h]) is None for h in group) and any(len(options[h]) == 3 for h in group):
                    break
            else:
                best_size = min(best_size, size)
                best_price = min(best_price, prod(len(options[h]) for h in removed))
    return best_size, best_price


def local_checks():
    rand = Random(328301)
    catalogs = ((3, 4), (3, 5, 6), (1, 2), (1,), (3, 5))
    prices = pinned = comparisons = 0
    for n in range(1, 33):
        weights = mask_capacities(n)
        pairs = sorted((2**a * 3**b, a * weights[2] + b * weights[3])
                       for a in range(n+1) for b in range(n+1-a))
        assert all(i < j and x < y for (i, x), (j, y) in zip(pairs, pairs[1:]))
        prices += len(pairs) - 1
    for n in range(2, 8):
        for trial in range(12):
            options = {v: rand.choice(catalogs) for v in range(n)}
            ports = {v: [1, 2, 4] for v in options}
            ends = {}
            for a, b in rand.sample(list(combinations(options, 2)), n*(n-1)//2):
                if ports[a] and ports[b] and rand.randrange(3):
                    ends[a, b] = ((a, ports[a].pop()), (b, ports[b].pop()))
            best_size, best_price = brute_cuts(ends, options)
            unit = minimum_service_separator(ends, options, unit=True)
            cut = minimum_service_separator(ends, options)
            assert len(unit) == best_size and prod(len(options[h]) for h in cut) == best_price
            for chosen in product(*(options[h] for h in cut)):
                fixed = dict(zip(cut, chosen, strict=True))
                result = solve_with_pins(ends, options, fixed)
                oracle = False
                for assignment in product(*(options[h] if h not in fixed else (fixed[h],) for h in options)):
                    legal = all(any(assignment[h] & port for h, port in row) for row in ends.values())
                    comparisons += 1
                    oracle |= legal
                assert (result is not None) == oracle
                if result is not None:
                    assert all(result[h] in options[h] for h in options)
                    assert all(result[h] == value for h, value in fixed.items())
                    assert all(any(result[h] & port for h, port in row) for row in ends.values())
                pinned += 1
    # Complete the three unused fork ports at a neutral high, giving a literal cubic K3,3.
    incidences = list(product(range(3), range(3, 6)))
    holes = {v: fork_holes(0) if v < 3 else (0, 1, 7) for v in range(6)}
    holes[5] = (0, 1, 2)
    rows = make_rows(scope_rules(incidences, holes))
    model = BinaryLowSource(Counter(rows))
    opt = {h: table.maximal for h, table in model.highs.items()}
    unit = minimum_service_separator(model.ends, opt, unit=True)
    weighted = minimum_service_separator(model.ends, opt)
    assert set(unit) == set(model.ternary) and len(unit) == 2
    # Zero-price, already fixed vertices can also occur in a minimum network cut.
    assert {h for h in weighted if len(opt[h]) > 1} == set(model.forks) and len(model.forks) == 3
    assert prod(len(opt[h]) for h in weighted) == 8
    assert len(rows) == 45 and literal_loss(rows, separated_service_word(rows)) == 0
    return prices, pinned, comparisons


def grid_checks():
    results = []
    for side in (2, 3, 5, 8):
        rows = joined_grids(side)
        model = BinaryLowSource(Counter(rows))
        options = {h: table.maximal for h, table in model.highs.items() if table.maximal != (0,)}
        cut = minimum_service_separator(model.ends, options)
        unit = minimum_service_separator(model.ends, options, unit=True)
        assert nx.is_biconnected(service_graph(model.ends, options)) and len(unit) == 4
        assert len(model.forks) == len(model.ternary) == 2*side**2
        assert len(cut) == 4 and all(h in model.forks for h in cut)
        internal = {low: ends for low, ends in model.ends.items() if all(h in cut for h, _ in ends)}
        assert internal
        truncated = {low: ends for low, ends in model.ends.items() if low not in internal}
        fixed_tests = Counter()
        for selected in product(*(options[h] for h in cut)):
            pins = dict(zip(cut, selected, strict=True))
            full = solve_with_pins(model.ends, options, pins)
            relaxed = solve_with_pins(truncated, options, pins)
            fixed_tests[full is not None, relaxed is not None] += 1
        assert fixed_tests == {(True, True): 2, (False, True): 4, (False, False): 10}
        try:
            block_service_word(Counter(rows))
        except ValueError as error:
            assert "both block enumeration costs" in str(error)
        else:
            raise AssertionError("the earlier block test must exhaust its public budget")
        prior = model.fit()
        word = separated_service_word(rows)
        assert word is not None and literal_loss(rows, word) == 0
        assert prior.failed == literal_loss(rows, prior.word) >= side**2 - 2
        results.append((side, len(rows), len(model.forks), len(cut), len(internal), prior.failed, 0))
    return results


def alternating_check():
    # Point-line incidence in the Fano plane. All seven matching demands have disjoint endpoints.
    edges = [(i, 7+(i+j) % 7) for i in range(7) for j in (0, 1, 3)]
    holes = {v: fork_holes(0) if v < 7 else (0, 1, 7) for v in range(14)}
    rows = make_rows(scope_rules(edges, holes), seed=40177)
    model = BinaryLowSource(Counter(rows))
    opts = {h: t.maximal for h, t in model.highs.items() if t.maximal != (0,)}
    assert nx.is_biconnected(service_graph(model.ends, opts))
    assert len(minimum_service_separator(model.ends, opts, unit=True)) == 7
    assert prod(len(opts[h]) for h in minimum_service_separator(model.ends, opts)) == 128
    for root, masks in opts.items():
        for mask in masks:
            local = opts | {root: (mask,)}
            assert prod(len(local[h]) for h in minimum_service_separator(model.ends, local)) >= 64
    try:
        separated_service_word(rows)
    except ValueError as error:
        assert "minimum separator enumeration" in str(error)
    else:
        raise AssertionError("the parent pin still leaves at least six compulsory choices")
    assert literal_loss(rows, model.fit().word) == 0
    return len(rows), len(model.lows)+1, 128, 64


def omission_and_fallback():
    # A complete 31-by-31 omission packet, with both star complements and switched private signs.
    a, b = tuple(range(1, 32)), tuple(range(32, 63))
    boundary = {a[0], b[0]}
    rng = Random(58102)
    gauge = {v: (-1 if rng.randrange(2) else 1) for v in a+b}
    sites = []
    for omit_a, omit_b, flip in product(a, b, (1, -1)):
        pivot = 63 + len(sites)
        signed_pivot = pivot if rng.randrange(2) else -pivot
        banks = []
        for data, omit, sign in ((a, omit_a, 1), (b, omit_b, -1)):
            values = [v * gauge[v] * flip for v in data if v != omit]
            banks.append(tuple((sign*signed_pivot, left, -sign*right)
                               for left, right in zip(values[::2], values[1::2], strict=True)))
        sites.append((pivot, banks))
    fixed = packet_autarky(sites, 0, boundary)
    assert fixed is not None and boundary.isdisjoint(fixed)
    row_checks = 0
    for left, right, complement in product((0,1), repeat=3):
        word = {v: bit ^ complement for v, bit in fixed.items()} | {a[0]: left, b[0]: right}
        for _, banks in sites:
            for rows in banks:
                assert literal_loss(rows, word) == 0
                row_checks += len(rows)
    raw = tuple(balanced_fallback(8))
    switches = {abs(v) for row in raw for v in row if rng.randrange(13) == 0}
    switched = [tuple(-v if abs(v) in switches else v for v in row) for row in raw]
    methods = []
    for decorated in (False, True):
        _, _, blocks = print_native(switched, decorated)
        printed = [tuple(reversed(row)) for block in blocks for row in block]
        rng.shuffle(printed)
        result = separated_numbered_pair(printed, 4)
        assert tuple(literal_loss(printed, word) for word in result.words) == result.costs == (0,0)
        methods.append((result.method, len(printed)))
    return row_checks, methods


def positive_native_rows(side=2, copies=4):
    old = joined_grids(side)
    frames, checks, indices = triangle_inventory(old, 271119)
    lift = SocketLift(frames, copies, 2*copies, Random(50139), by_sign=True)
    raw = ordinary_rows(tuple(lift.materialize()))
    rng = Random(79611)
    switches = {v for v in sorted({abs(v) for row in raw for v in row}) if rng.randrange(2)}
    return [tuple(-v if abs(v) in switches else v for v in row) for row in raw], checks, indices


def emit_native(folder):
    raw, checks, indices = positive_native_rows()
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        rng = Random(26133 + int(decorated))
        printed = [tuple(rng.sample(row, 3)) for block in blocks for row in block]
        rng.shuffle(printed)
        path = folder / ("decorated.rows" if decorated else "bare.rows")
        with path.open("wb") as stream:
            for row in printed:
                stream.write(ROW.pack(*row))
        print("Emitted", len(raw), checks, indices, len(printed), file_digest(path), flush=True)


def receive_native(path):
    printed = tuple(ROW.iter_unpack(path.read_bytes()))
    names = {abs(v) for row in printed for v in row}
    # No old scopes, layout, generating length, map or input witness go to either reader.
    result = separated_numbered_pair(printed, 4)
    prior = numbered_triangle_services(printed)
    actual = []
    for candidate in (result, prior):
        assert candidate is not None
        assert all(word.keys() == names for word in candidate.words)
        costs = tuple(literal_loss(printed, word) for word in candidate.words)
        assert costs == candidate.costs
        actual.append(costs)
    model = BinaryLowSource(prior.clauses)
    opts = {h: t.maximal for h, t in model.highs.items()}
    cut = minimum_service_separator(model.ends, opts)
    assert len(model.forks) == len(model.ternary) == 8
    assert prod(len(opts[h]) for h in cut) == 16
    assert result.method == "signed triangles" and actual == [(0, 0), (8, 8)]
    assert result.block_length == prior.length == 4 and prior.old_loss == 2
    print("Received", file_digest(path), len(printed), len(names), result.block_length, prior.length,
          prior.old_loss, actual, flush=True)


def native_checks():
    with tempfile.TemporaryDirectory(prefix="pnp-service-separator-") as name:
        folder = Path(name)
        emit_native(folder)
        for path in sorted(folder.glob("*.rows")):
            subprocess.run([sys.executable, "-B", __file__, "--receive", str(path)], check=True)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--receive":
        receive_native(Path(sys.argv[2]))
    else:
        print("Exact product orders, separator assignments and exhaustive mode assignments", local_checks(), flush=True)
        print("Biconnected grids (side, old rows, forks, separator, internal lows, earlier loss, new loss)",
              grid_checks(), flush=True)
        print("Alternating signed old rows, budget, initial price, lower after pin", alternating_check(), flush=True)
        print("Signed omission row checks and compiler fallback scores", omission_and_fallback(), flush=True)
        native_checks()
