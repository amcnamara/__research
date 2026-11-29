"""Exhaustive printed rate extrema and actual two-window lane events on split occurrences."""

from collections import defaultdict
from itertools import product
from random import Random

from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from matched_cell_renewals_in_the_split_walk import MatchedCells
from paired_core_counts_in_the_split_walk import PairedCoreTopology, WindowEvents, occupation_bounds
from walking_after_mandatory_occurrence_splitting import SplitRows


def read_counts(topology, word):
    local = topology.unpack(word)
    return [topology.counts(i, x) for i, x in enumerate(local)]


def printed_extrema():
    k = 4
    model = SplitRows(frontend(k, oriented_graph(k, Random(14675))))
    graph = PairedCoreTopology(model, k)
    checked = patterns = 0
    for site in (0, k):
        width = graph.width[site]
        for j in range(width):
            pair = (graph.names[site][j], graph.names[site][j+width])
            rows = [row for row in model.effective if any(abs(v) in pair for v in row)]
            seen = {abs(v) for row in rows for v in row}
            # Preserve the count at every involved position, even if just one donor lane appears.
            coordinates = set()
            for v in tuple(seen):
                owner, local = graph.position[v]
                d = graph.width[owner]
                if local < 2*d:
                    slot = local % d
                    coordinates.add((owner, slot))
                    seen.update((graph.names[owner][slot], graph.names[owner][slot+d]))
            indices = sorted(seen)
            coordinates = sorted(coordinates)
            extremal = defaultdict(lambda: [6, 0, 0, 6])
            expected = {}
            for assignment in range(1 << len(indices)):
                bits = [0] * model.clones
                for a, v in enumerate(indices):
                    bits[v-1] = (assignment >> a) & 1
                values = tuple(bits[graph.names[i][s]-1] + bits[graph.names[i][s+graph.width[i]]-1]
                               for i, s in coordinates)
                if values not in expected:
                    counts = [[0]*d for d in graph.width]
                    for (i, s), n in zip(coordinates, values):
                        counts[i][s] = n
                    expected[values] = (graph.extremal_rates(counts, site, j)
                                        + graph.extremal_rates(counts, site, j, upper=True))
                birth = death = 0
                for row in rows:
                    if any(bits[abs(v)-1] ^ (v < 0) for v in row):
                        continue
                    for v in row:
                        if abs(v) in pair:
                            birth += v > 0
                            death += v < 0
                extremal[values][0] = min(extremal[values][0], birth)
                extremal[values][1] = max(extremal[values][1], death)
                extremal[values][2] = max(extremal[values][2], birth)
                extremal[values][3] = min(extremal[values][3], death)
                checked += 1
            assert {key: tuple(value) for key, value in extremal.items()} == expected
            patterns += len(expected)
    return checked, patterns


def monotone_and_lost_births():
    # Check generator comparisons at a tied coordinate for every ordered pair of exteriors.
    comparable = [(x, y) for x in range(3) for y in range(x, 3)]
    checked = 0
    for here in range(3):
        for (p, pp), (s, ss), (a, aa), (b, bb) in product(comparable, repeat=4):
            neutral = (max(0, p-here), min(here, 2-s))
            larger = (max(0, pp-here), min(here, 2-ss))
            assert neutral[0] <= larger[0] and neutral[1] >= larger[1]
            assert neutral[0]+2*(here == 0 and a == 2) <= larger[0]+2*(here == 0 and aa == 2)
            assert neutral[1]+min(here, (a == 0)+(b == 0)) >= larger[1]+min(here, (aa == 0)+(bb == 0))
            checked += 1
    # Both signed pairs can send, yet each particular destination can have zero rate at n=1.
    marks = [[2*((word >> lane) & 1) for lane in (0, 1)] for word in (1, 2)]
    assert all(sum(row) == 2 for row in marks) and all(min(column) == 0 for column in zip(*marks))
    assert MatchedCells.reset_floor().numerator * (1 << 307) > MatchedCells.reset_floor().denominator
    return checked


def marked_windows():
    rng = Random(709381)
    windows = double_events = single_events = marks = 0
    for k in (4, 8, 16):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        graph = PairedCoreTopology(model, k)
        for chance in (1, 4, 12):
            bits = [int(rng.randrange(chance) == 0) for _ in range(model.clones)]
            counts = read_counts(graph, bits)
            previous = None
            for window in range(12):
                events = WindowEvents.begin(counts)
                for _ in range(192*k):
                    row = rng.choice(model.effective)
                    chosen = rng.randrange(3)
                    marks += 1
                    if chosen >= len(row) or any(bits[abs(v)-1] ^ (v < 0) for v in row):
                        continue
                    v = abs(row[chosen])
                    site, local = graph.position[v]
                    width = graph.width[site]
                    bits[v-1] ^= 1
                    if local < 2*width:
                        after = list(counts)
                        at_site = list(counts[site])
                        at_site[local % width] += 2*bits[v-1]-1
                        after[site] = tuple(at_site)
                        events.record(graph, counts, after, site, local % width)
                        counts = after
                assert counts == read_counts(graph, bits)
                double_events += len(events.first_double)
                single_events += len(events.single_sender)
                if previous is not None:
                    upper = occupation_bounds(graph, previous, events, counts)
                    for lo, hi, label in ((0, k, "P"), (k, 2*k, "Q")):
                        assert sum(any(row) for row in counts[lo:hi]) <= upper[label]
                    windows += 1
                previous = events
            local = graph.unpack(bits)
            actual = sum(not any(bits[abs(v)-1] ^ (v < 0) for v in row) for row in model.effective)
            assert sum(graph.local_loss(i, x, counts) for i, x in enumerate(local)) == actual
    assert double_events and single_events
    return windows, marks, double_events, single_events


def real_colour_witnesses():
    # Same visible counts on a literal incoming pair, distinct generators.
    k = 4
    model = SplitRows(frontend(k, oriented_graph(k, Random(7921))))
    graph = PairedCoreTopology(model, k)
    dest, slot = next(iter(graph.incoming))
    src, tail = graph.incoming[dest, slot]
    source_width = graph.width[src]
    marks = []
    for lane in (0, 1):
        word = [0]*model.clones
        word[graph.names[src][tail % source_width + lane*source_width]-1] = 1
        pair = graph.receivers[src, tail % source_width]
        counts = []
        for to, j in pair:
            ids = {graph.names[to][j], graph.names[to][j+graph.width[to]]}
            counts.append(sum(sum(v in ids for v in row) for row in model.effective[:16*k]
                              if not any(word[abs(v)-1] ^ (v < 0) for v in row)))
        marks.append(counts)
    assert sorted(marks) == [[0, 2], [2, 0]]
    return marks


if __name__ == "__main__":
    print("literal color assignments and sharp count-rate intervals", *printed_extrema())
    print("ordered exterior comparisons", monotone_and_lost_births())
    print("window pairs, native clock choices, new double sites, singleton-tail reactivations", *marked_windows())
    print("printed head-birth multiplicities at identical counts", real_colour_witnesses())
