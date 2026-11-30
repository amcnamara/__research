"""Compare recovered signed requests with their multiplicities on double-edge fork cells."""

from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations, product
from math import prod
from random import Random
from struct import Struct

import networkx as nx

from binary_low_services_on_numbered_sat import BinaryLowSource
from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from check_articulation_service_words_on_binary_low_sat import fork_holes, scope_rules
from check_binary_low_services_on_signed_sat_covers import literal_loss, make_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_weighted_majority_on_one_joined_signed_sat_print import diagnostic_frames
from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word
from direct_native_costs_on_pooled_numbered_sat_stars import ordered_star_signature
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import (
    distinct_fork_word, distinct_or_safe_word, fitted_requests, numbered_request_pair, request_matching,
)
from matched_components_at_the_clause_cutoff import maximum_matching
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from reading_signed_sat_multiplicities_with_two_calibrated_banks import numbered_occurrence_comparisons
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from matching_certificates_on_bipartite_sat_service_blocks import shore_matching_word, shore_or_matching_word
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from reframing_safe_matching_on_two_signed_sat_regions import matching_frame
from separating_mixed_services_on_numbered_sat import (
    minimum_service_separator, separated_numbered_pair, separated_service_word, separator_or_matching_word,
)
from setting_matched_sites_last_on_numbered_folded_sat import last_matching_assignment, matching_last_old_word


@dataclass
class ForkRequests:
    source: BinaryLowSource
    forks: tuple
    raw: tuple
    distinct: tuple
    triple_ports: dict


def read_fork_requests(rows):
    source = BinaryLowSource(Counter(rows))
    forks = tuple(sorted(source.forks))
    ids = {h: i for i, h in enumerate(forks, 1)}
    triple_ports = {h: [] for h in source.ternary}
    requests = []
    for ends in source.ends.values():
        literals, others = [], []
        for h, port in ends:
            if h in ids:
                low, high = source.highs[h].maximal
                if bool(low & port) == bool(high & port):
                    raise ValueError("expected disjoint fork modes covering the active port")
                literals.append(ids[h] if high & port else -ids[h])
            elif h in triple_ports:
                others.append((h, port))
            else:
                raise ValueError("expected fork or three-choice active highs")
        if not others:
            requests.append(literals)
        elif len(others) == 1:
            (h, port), = others
            triple_ports[h].append((literals[0], port))
        else:
            raise ValueError("adjacent three-choice highs require a general component projection")
    for ports in triple_ports.values():
        if {p for _, p in ports} != {1, 2, 4}:
            raise ValueError("a three-choice high must receive three different ports")
        requests.append([lit for lit, _ in ports])
    raw = tuple(tuple(sorted(r)) for r in requests)
    distinct = tuple(sorted({tuple(sorted(set(r))) for r in raw if not any(-v in r for v in r)}))
    return ForkRequests(source, forks, raw, distinct, triple_ports)


def double_fork_formula(base_edges, matching):
    """Use the edge order only when writing the instance. Readers receive the signed clauses."""
    base = nx.Graph()
    base.add_edges_from(base_edges)
    n = len(base)
    if set(base) != set(range(n)) or set(dict(base.degree()).values()) != {3}:
        raise ValueError("expected a simple cubic base numbered from zero")
    if not nx.is_perfect_matching(base, matching):
        raise ValueError("the distinct middle pairs must be a perfect matching")
    distinguished = {frozenset(e) for e in matching}
    holes = {v: (0, 1, 7) for v in base}
    edges = []
    for i, (a, b) in enumerate(sorted(base.edges())):
        x, y = n + 2*i, n + 2*i+1
        edges.extend(((a, x), (x, y), (x, y), (y, b)))
        if frozenset((a, b)) in distinguished:
            holes[x], holes[y] = fork_holes(1), fork_holes(0)
        else:
            holes[x], holes[y] = fork_holes(0), fork_holes(2)
    return make_rows(scope_rules(edges, holes))


def old_baselines(rows):
    counts = Counter(rows)
    source = BinaryLowSource(counts)
    last = last_matching_assignment(counts)
    graph = nx.Graph()
    for ends in source.ends.values():
        graph.add_edge(ends[0][0], ends[1][0])
    reports = {"old clauses": sum(counts.values()), "forks": len(source.forks),
               "three choices": len(source.ternary), "bipartite active": nx.is_bipartite(graph),
               "safe word": literal_loss(rows, source.fit().word), "last matching": last.failed_clauses,
               "fixed shore exists": shore_matching_word(rows) is not None}
    try:
        separated_service_word(counts)
    except ValueError as exc:
        reports["separator refusal"] = str(exc)
    reports["separator fallback"] = literal_loss(rows, separator_or_matching_word(counts))
    try:
        frame = matching_frame(counts)
    except ValueError as exc:
        reports["prior reframing"] = str(exc)
    else:
        reports["prior reframing"] = literal_loss(rows, frame.word)
    return reports


def small_rows():
    return double_fork_formula(tuple(combinations(range(4), 2)), {(0, 2), (1, 3)})


def signed_ordinary(copies):
    frames, measured, indices = triangle_inventory(small_rows(), 1709)
    socket = SocketLift(frames, copies, 2*copies, Random(14013), by_sign=True)
    ordinary = ordinary_rows(tuple(socket.materialize()))
    rng = Random(17125)
    switch = {v for v in sorted({abs(i) for _, a, b in ordinary for i in (a, b)})
              if rng.getrandbits(1)}
    return [(p, -a if abs(a) in switch else a, -b if abs(b) in switch else b)
            for p, a, b in ordinary], measured, indices


def signed_print(ordinary, decorated):
    groups = print_native(ordinary, decorated)[2]
    printed = [tuple(reversed(row)) for group in groups for row in group]
    Random(3713 + int(decorated)).shuffle(printed)
    return printed


def budget_checks(rows, all_pins=False):
    system = read_fork_requests(rows)
    source = system.source
    t = len(source.ternary)
    assert len(rows) == 30*t and len(source.lows) == 6*t and len(system.forks) == 3*t
    assert len(set(rows)) == len(rows) and set(Counter(abs(v) for row in rows for v in row).values()) == {5}
    assert len(system.raw) == 4*t and len(request_matching(system.raw)) == 3*t
    assert len(system.distinct) == len(request_matching(system.distinct)) == 3*t
    assert Counter(map(len, system.distinct)) == {2: 2*t, 3: t}
    occurrences = Counter(v for row in system.distinct for v in row)
    assert all(occurrences[v] and occurrences[-v] for v in range(1, len(system.forks)+1))
    assert sum(occurrences[v]+occurrences[-v] == 3 for v in range(1, len(system.forks)+1)) == t
    # At equal clause and variable counts, both minority occurrences would need weight one.
    assert any(len(row) == 2 and all(occurrences[v] == 1 and occurrences[-v] == 2 for v in row)
               for row in system.distinct)
    neighbors = [{abs(v) for v, _ in system.triple_ports[h]} for h in source.ternary]
    assert all(len(group) == 3 for group in neighbors)
    assert len(set().union(*neighbors)) == 3*t
    options = {v: source.highs[v].maximal for v in (*source.forks, *source.ternary)}
    roots = tuple(options) if all_pins else (source.forks[0], source.ternary[0])
    for root in (None, *roots):
        for mask in (options[root] if root else (None,)):
            local = dict(options)
            if root:
                local[root] = (mask,)
            cut = minimum_service_separator(source.ends, local)
            assert prod(len(local[v]) for v in cut) == 3**(t-int(root in source.ternary))
    old = source.fit()
    assert old.failed == t and literal_loss(rows, old.word) == t
    word = distinct_fork_word(rows)
    assert word is not None and literal_loss(rows, word) == 0
    return t, old.failed, len(system.raw), len(system.distinct)


def growing_sources():
    from check_disjoint_paths_and_words_on_mixed_sat_service_expanders import ramanujan_samples

    yield small_rows()
    for neighbors in ramanujan_samples():
        n = len(neighbors)
        matched, _ = maximum_matching(range(n), dict(enumerate(neighbors)))
        base = [(i, n+j) for i, row in enumerate(neighbors) for j in row]
        yield double_fork_formula(base, {(i, n+j) for i,j in matched.items()})


def raw_costs_at_every_fork_mode(rows):
    system = read_fork_requests(rows)
    source = system.source
    largest = 0
    for word in product((0, 1), repeat=len(system.forks)):
        bits = dict(enumerate(word, 1))
        def false(row):
            return all(bits[abs(v)] == (v < 0) for v in row)
        raw = sum(map(false, system.raw))
        simple = sum(map(false, system.distinct))
        demands = {h: source.highs[h].maximal[bit] for h, bit in zip(system.forks, word, strict=True)}
        for h, ports in system.triple_ports.items():
            need = sum(port for lit, port in ports if false((lit,)))
            demands[h] = need if need != 7 else 3
        assert literal_loss(rows, source.fill(demands)) == raw
        assert simple <= raw <= simple + len(source.ternary)
        largest = max(largest, raw-simple)
    assert largest == len(source.ternary)
    return 1 << len(system.forks), largest


def safe_donation(frames, occurrences):
    """The fixture looks for a failed row in the marker's public physical frame."""
    sites = {abs(v) for frame in frames for v in frame}
    identity = {v: (v, 0) for v in sites}
    reversed_banks = {}
    for i, frame in enumerate(frames[::2], 1):
        pairs = zip(frame[::2], frame[1::2], strict=True)
        star = [(i if j<15 else -i, a, b) for j, (a, b) in enumerate(pairs)]
        banks = ordered_star_signature(star, identity)
        reversed_banks[i] = int(banks[::-1] < banks)
    counts = Counter({tuple(-v if reversed_banks[abs(v)] else v for v in row): len(items)
                      for row, items in occurrences.items()})
    word = BinaryLowSource(counts).fit().word
    return {v: bit ^ reversed_banks[v] for v, bit in word.items()}


def calibrated_ordinary(repeats):
    frames, measures = diagnostic_frames(False, marker_rows=small_rows(), choose_center=safe_donation,
                                         scoring_repeats=repeats)
    return ordinary_rows(tuple(enumerate(frames))), measures


def calibrated_scores(printed):
    named = {abs(v) for row in printed for v in row}
    charts = []
    best = {}
    def safe(rows):
        try:
            return BinaryLowSource(rows).fit().word
        except ValueError:
            return None
    def distinct(rows):
        try:
            return distinct_fork_word(rows)
        except ValueError:
            return None
    for result in numbered_occurrence_comparisons(printed, additional_centers={"safe": safe, "SDR": distinct}):
        costs = {}
        for label, pairs in result.readouts.items():
            measured = tuple(literal_loss(printed, word) for word, _ in pairs)
            assert measured == tuple(c for _, c in pairs)
            assert all(set(word) == named for word, _ in pairs)
            costs[label] = measured
            if label not in best or (max(measured), sum(measured)) < (max(best[label]), sum(best[label])):
                best[label] = measured
        charts.append((result.length, costs))
    return best, charts


def replay_printed(printed):
    """Every reader in the comparison operates on these same signed integers."""
    named = {abs(v) for row in printed for v in row}
    digest = sha256()
    encode = Struct("<iii")
    for row in printed:
        digest.update(encode.pack(*row))
    reports = {}

    def verify(words, costs):
        assert all(set(w) == named for w in words)
        assert tuple(literal_loss(printed, w) for w in words) == tuple(costs)

    pair = separated_numbered_pair(printed, 2)
    verify(pair.words, pair.costs)
    reports["separator"] = pair.method, pair.block_length, pair.costs
    del pair
    for label, chooser in (("safe", None), ("shore or safe", shore_or_matching_word),
                           ("matched last", matching_last_old_word), ("distinct", distinct_or_safe_word)):
        pair = numbered_triangle_services(printed, chooser)
        assert pair is not None
        verify(pair.words, pair.costs)
        reports[label] = pair.length, pair.old_loss, pair.costs
        if label == "distinct":
            system = read_fork_requests(pair.clauses)
            reports["read old"] = old_baselines(pair.clauses)
            reports["requests"] = (len(system.raw), len(request_matching(system.raw)),
                                   len(system.distinct), len(request_matching(system.distinct)))
        del pair
    # The public nearest API returns one word; complete its actual opposite exterior as well.
    word, cost = closest_numbered_word(printed)
    source, decorated = record_from_native(printed)
    stars = {s.pivot: source.rows[30*i:30*(i+1)] for i, s in enumerate(source.stars)}
    opposite = {abs(v): 1 - word[abs(v)] for _, a, b in source.rows for v in (a, b)}
    second, second_cost = complete_literal_word(printed, source.rows, decorated, {v: v for v in named},
                                               stars, opposite)
    verify((word, second), (cost, second_cost))
    reports["public nearest and its opposite"] = cost, second_cost
    return digest.hexdigest(), len(printed), len(named), reports


def check_old():
    rows = small_rows()
    source = BinaryLowSource(Counter(rows))
    assert raw_costs_at_every_fork_mode(rows) == (4096, 4)
    pins = {h: table.maximal[0] for h, table in source.highs.items()}
    fixed = fitted_requests(rows, pins)
    assert (fixed.empty_requests, fixed.deficiency, fixed.loss) == (4, 0, 4)
    assert literal_loss(rows, fixed.word) == 4
    return [budget_checks(sample, all_pins=i == 0) for i, sample in enumerate(growing_sources())]


def check_ordinary(decorated):
    rows, _, _ = signed_ordinary(4)
    printed = signed_print(rows, decorated)
    digest, row_count, sites, reports = replay_printed(printed)
    expected_digest = ("ecc94913be83908d51f784fc1fd9ce15c87368002502f8ddb5cf770f515be279",
                       "ed1c04fd3719531d5d60dd8fea759926fbd23d3de7e88ace612cc47a9dbcbd4e")
    assert digest == expected_digest[decorated]
    assert (row_count, sites) == ((432000, 229537) if decorated else (328320, 177697))
    assert reports["public nearest and its opposite"] == (1705, 1701)
    assert reports["requests"] == (16, 12, 12, 12)
    assert reports["separator"][2] == reports["safe"][2] == reports["shore or safe"][2] == (12, 12)
    assert reports["matched last"][2] == (8, 8)
    assert reports["distinct"] == (4, 0, (0, 0))
    public = numbered_request_pair(printed, 2)
    assert public.costs == tuple(literal_loss(printed, word) for word in public.words) == (0, 0)
    return digest, reports


def check_calibrated(decorated):
    rows, measures = calibrated_ordinary(4)
    printed = signed_print(rows, decorated)
    best, charts = calibrated_scores(printed)
    assert len(printed) == (303000 if decorated else 230280)
    assert best["safe"] == (1394, 1394)
    assert best["SDR"] == (0, 0)
    assert best["weighted"] == best["distinct"] == (4, 4)
    assert {length for length, _ in charts} == {None, 1}
    bank = numbered_bank_pair(printed)
    assert bank.costs == tuple(literal_loss(printed, w) for w in bank.words) == (24, 24)
    return measures, best, bank.costs


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("section", nargs="?", default="all", choices=("old", "triangle", "calibrated", "all"))
    parser.add_argument("--printer", choices=("bare", "decorated", "both"), default="both")
    args = parser.parse_args()
    if args.section in ("all", "old"):
        print("Raw and distinct request controls", check_old(), flush=True)
    formats = (False, True) if args.printer == "both" else (args.printer == "decorated",)
    for decorated in formats:
        if args.section in ("all", "triangle"):
            print("Triangle packet", decorated, check_ordinary(decorated), flush=True)
        if args.section in ("all", "calibrated"):
            print("Calibrated packet", decorated, check_calibrated(decorated), flush=True)
