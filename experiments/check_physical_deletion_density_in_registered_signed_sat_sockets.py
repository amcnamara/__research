"""Price the accepted socket stage, its actual repairs, and complete numbered readouts."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_one_hidden_clone_class_after_physical_sat_cycles import socket_input
from check_rank_priced_quartet_fits_on_expanding_sat_packets import check_full
from check_selecting_native_sat_words_with_hidden_replication import print_permuted
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    BASE_ERROR, DEGREE, REPAIR, balanced_fallback, connect_and_complement, log_bounds,
)
from physical_deletion_density_in_registered_signed_sat_sockets import (
    SocketBlockWord, lower_rate, retained_base,
)
from recovering_one_balancing_clone_class_from_numbered_sat_clauses import first_balancing_cloud_pair
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from repeated_star_parities_in_the_signed_socket_lift import disjoint_repairs, sizing
from signed_group_feedback_sets_on_numbered_sat_banks import balanced_coordinates, opposition_graph


def check_triangle_frame(fixture, frames, stats):
    sites = tuple(fixture.triangle)
    counts = Counter(v for frame in frames for v in frame)
    assert len(counts) == 1000 and all(counts[v] == counts[-v] for v in counts)
    assert tuple(counts[v] for v in sites) == (8, 4, 4)
    small = set(sites[1:])
    sides = defaultdict(Counter)
    toward = Counter()
    for _, a, b in fixture.rows:
        if {abs(a), abs(b)} <= set(sites):
            side = tuple(sorted((abs(a), abs(b))))
            sides[side][1 ^ (a < 0) ^ (b < 0)] += 1
        for v, neighbor in ((a, b), (b, a)):
            if abs(v) in small:
                assert abs(neighbor) in sites
                toward[v, abs(neighbor)] += 1
    assert len(sides) == 3 and all(list(c.values()) == [4] for c in sides.values())
    assert sum(next(iter(c)) for c in sides.values()) % 2 == 1
    assert set(toward.values()) == {2} and len(toward) == 8
    graph = opposition_graph((a, b) for _, a, b in fixture.rows)
    assert balanced_coordinates(graph, graph.keys()) is None
    for v in sites:
        assert balanced_coordinates(graph, graph.keys()-{v}) is not None
    for repetitions in (1, 2, 3):
        halves = tuple(frame for frame in frames[::2] for _ in range(repetitions))
        prepared = connect_and_complement(halves, 2*31**2*BASE_ERROR.denominator, True)
        assert prepared == tuple(s for i in range(0, 32, 2) for _ in range(repetitions)
                                 for s in frames[i:i+2])
        stats["connected signed base frames checked"] += len(prepared)


def conditioned_triangle(stats):
    # Each of A,B,C has two physical clones. Its + and - pools each use both clones
    # exactly once. Each abstract pair is present once at each common sign.
    abstract = ((0, 1), (1, 2), (2, 0))
    layouts = []
    for mask in range(64):
        positions = Counter()
        edges = []
        for u, v in abstract:
            for sign in range(2):
                pair = []
                for site in (u, v):
                    pool = 2*site + sign
                    clone = positions[pool] ^ ((mask >> pool) & 1)
                    positions[pool] += 1
                    pair.append(2*site+clone)
                edges.append(tuple(pair))
        assert set(positions.values()) == {2}
        layouts.append(edges)
    for word in product((0, 1, 2), repeat=6):
        pairs = [word[2*i:2*i+2] for i in range(3)]
        wrong = [F(sum(x == y and x != 2 for x, y in product(pairs[u], pairs[v])), 4)
                 for u, v in abstract]
        z = [F(pair.count(2), 2) for pair in pairs]
        assert sum(wrong) >= prod(1-v for v in z) >= 1-sum(z)
        independent = prod((1-F(255, 256)*p)**2 for p in wrong)
        profile_chance = F(1, 4**sum(a != b for a, b in pairs))
        losses = [sum(word[u] == word[v] and word[u] != 2 for u, v in edges)
                  for edges in layouts]
        physical = F(sum(256**(6-x) for x in losses), 64*256**6)
        assert physical * profile_chance <= independent
        for mask, x in enumerate(losses):
            assert all(abs(x-losses[mask ^ (1 << j)]) <= 2 for j in range(6))
        stats["conditioned triangle mismatch counts"] += len(layouts)
        stats["signed transposition changes"] += 6*len(layouts)


def four_cycles(labels):
    pair_positions = defaultdict(list)
    for j, sites in enumerate(labels):
        for edge in combinations(sorted(sites), 2):
            pair_positions[edge].append(~j)
    return [(*sites, u, v) for sites, positions in pair_positions.items()
            for u, v in combinations(positions, 2)]


def actual_switch_counts(stats):
    base = ((1, 2, 3, 4), (-1, -2, -3, -4))
    for copies, seed in ((384, 0), (384, 3), (1536, 13), (1536, 19), (3072, 31)):
        lift = SocketLift(base, copies, 4, Random(seed), by_sign=True)
        before = four_cycles(lift.labels)
        used = Counter(v for cycle in before for v in cycle)
        quota = Counter(v for _, frame in lift.materialize() for v in frame)
        assert set(quota.values()) == {2}
        switches = disjoint_repairs(lift, 4, 500)
        if switches is None:
            assert max(used.values()) > 1 or len(used) > 500
            stats["rejected repair layouts"] += 1
            continue
        assert len(switches) == len(before) == len(used)//4 and len(used) <= 500
        assert not four_cycles(lift.labels)
        assert Counter(v for _, frame in lift.materialize() for v in frame) == quota
        endpoints = set()
        for (i, a), (j, b) in switches:
            assert base[i//copies][a] == base[j//copies][b]
            changed = {~i, ~j, lift.labels[i][a], lift.labels[j][b]}
            assert len(changed) == 4 and not endpoints.intersection(changed)
            endpoints.update(changed)
        stats["allowed four-cycle repairs counted"] += len(switches)
        stats["sign quotas after actual repairs"] += len(quota)


def check_parameters(stats):
    min_units = 2**16
    _, upper_two = log_bounds(F(2))
    kappa = lower_rate()
    assert kappa > F(59, 1000)
    assert (kappa-F(1, 20))*min_units > (12*(8*DEGREE*min_units+1).bit_length()+1)*upper_two
    schedules = []
    for repeats, power in ((1, 4), (1, 416), (1, 512), (1, 1024), (2, 4), (64, 4),
                           (2**700, 4)):
        copies, girth, budget = sizing(32*repeats, 1000, replication_power=power)
        volume = repeats * copies
        assert copies % DEGREE == 0 and copies >= min_units*DEGREE
        assert budget == min(int(REPAIR*32*volume), copies//(16*DEGREE))
        assert 2*(budget//4) <= F(volume, 32*DEGREE)
        if repeats == 1:
            assert budget == copies//2**43
        if power >= 416 or repeats > 64:
            assert girth >= 6
        schedules.append((repeats, copies))
        print("registered", repeats.bit_length(), power, "L bits", copies.bit_length(),
              "girth cutoff", girth, "repair bound bits", (budget//4).bit_length(), flush=True)
    for half_degree in range(1, 13):
        for copies in (2*half_degree, 4*half_degree, 9*half_degree):
            side = F(comb(2*copies, half_degree), comb(4*copies, half_degree))
            given = F(comb(2*copies-half_degree, half_degree), comb(4*copies-half_degree, half_degree))
            assert given**2 <= side**2 <= F(1, 2**(2*half_degree))
            stats["single-neighbor clone comparisons"] += 1
    return schedules


def grouped_addresses(block, baseline, frames, repeats, copies, stats):
    previous = 0
    signed_counts = Counter(v for f in frames for v in f)
    for v, end in zip(block.names, block.ends, strict=True):
        assert block.bit(previous+1) == block.bit(end) == baseline[v]
        assert (end-previous)*(DEGREE//2) == signed_counts[v]*repeats*copies
        assert signed_counts[-v] == signed_counts[v]
        previous = end
        stats["registered signed cloud quotas"] += 2
    assert block.bit(block.anchor) == baseline[block.base_anchor]
    for i, p in enumerate(block.pivots):
        for repetition, rep in product({0, repeats-1}, {0, copies-1}):
            pivot = (2*repeats*(i//2)+2*repetition+i%2)*copies+rep
            assert block.bit(block.exterior_count+pivot+1) == baseline[p]
            for slot in range(30*block.width):
                address = block.anchor+1+30*block.width*pivot+slot
                assert block.bit(address) == baseline[block.base_anchor+1+30*block.width*i+slot]
                stats["registered private address comparisons"] += 1


def checked_readouts(fixture, frames, schedules, stats):
    base_rows = fixture.rows
    physical_rows, lift = socket_input()
    assert len(set(lift.labels[0]) & set(lift.labels[1])) == 58
    for decorated in (False, True):
        base_print = print_permuted(base_rows, decorated, 19)
        read = first_balancing_cloud_pair(base_print)
        assert read.length == 1 and len(read.removed_sites) == 1
        check_full(base_print, base_rows, read.words, (0, 0), stats)
        received = print_permuted(physical_rows, decorated, 745)
        hidden = first_balancing_cloud_pair(received)
        assert hidden.length == 4 and len(hidden.removed_sites) == 4
        check_full(received, physical_rows, hidden.words, (0, 0), stats)
        native = []
        for original in read.words:
            block = SocketBlockWord(base_rows, original, 1, 32, 64, decorated)
            native.append({i: block.bit(i) for i in range(1, block.size+1)})
            for repeats, copies in schedules:
                actual = SocketBlockWord(base_rows, original, repeats, copies, DEGREE, decorated)
                grouped_addresses(actual, original, frames, repeats, copies, stats)
                assert actual.pivot_count == 32*repeats*copies
                assert actual.exterior_count == 1920*repeats*copies//DEGREE
                assert len(base_print)*repeats*copies == (25 if decorated else 19)*30*actual.pivot_count
        check_full(received, physical_rows, native, (0, 0), stats)
    # The fixed fallback also admits complementary exteriors at the same all-zero pivots.
    for p, a, b in balanced_fallback(64):
        assert p < 0 or (a < 0) != (b < 0)
        stats["fallback rows for the common-pivot pair"] += 1


def main():
    stats = Counter()
    fixture, frames = retained_base()
    check_triangle_frame(fixture, frames, stats)
    conditioned_triangle(stats)
    actual_switch_counts(stats)
    schedules = check_parameters(stats)
    checked_readouts(fixture, frames, schedules, stats)
    print("rate lower bound", float(lower_rate()), dict(stats), flush=True)


if __name__ == "__main__":
    main()
