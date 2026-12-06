"""Literal held-out check for acquired occurrence counts and their witnessed native prices."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

import networkx as nx

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from check_punctured_endpoint_counts_on_signed_sat_prints import majority_rules, traced_public_read
from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_signed_sat_multiplicities_with_two_calibrated_banks import numbered_occurrence_comparison


def old_clauses(swapped):
    return [tuple((-1 if hole >> j & 1 else 1)*(v+1) for j, v in enumerate(sites))
            for sites, holes in majority_rules(3, swapped) for hole in holes]


def donation_records(frames, choose_center=None, select_rows=None):
    """Pick a missed old clause and a satisfied incident clause using the first printed owner."""
    graph = nx.Graph()
    for owner, frame in enumerate(frames[::2], 1):
        for j, (a, b) in enumerate(zip(frame[::2], frame[1::2])):
            graph.add_edge(abs(a), abs(b), owner=owner, bank=int(j>=15), signed=(a, b))
    occurrences = defaultdict(list)
    for component in nx.connected_components(graph):
        if len(component) != 3:
            continue
        edges = [d for _, _, d in graph.subgraph(component).edges(data=True)]
        row = tuple(sorted((d["owner"]*(-1 if d["bank"] else 1) for d in edges), key=abs))
        occurrences[row].append({d["owner"]: (d["bank"], d["signed"]) for d in edges})
    center = majority_word(occurrences) if choose_center is None else choose_center(frames, occurrences)
    failed = [row for row in occurrences if all(center[abs(v)] == (v<0) for v in row)]
    if select_rows is None:
        first = min(failed, key=lambda c: tuple(map(abs, c)))
    else:
        first, second = select_rows(occurrences, center)
        if first not in failed:
            raise ValueError("the selected donor clause must be false at the stated center")
    owner = min(map(abs, first))
    opposite = -next(x for x in first if abs(x) == owner)
    if select_rows is None:
        second = next(c for c in sorted(occurrences) if opposite in c and
                      any(center[abs(v)] != (v<0) for v in c))
    elif second not in occurrences or opposite not in second or second in failed:
        raise ValueError("the second donor must pass with the opposite owner literal")
    return owner, center[owner], [(row, occurrences[row][0][owner]) for row in (first, second)], occurrences


def diagnostic_frames(swapped, *, probes=12, frequency_votes=False, marker_rows=None,
                      choose_center=None, scoring_repeats=1, select_rows=None):
    """One original marker star per old site, two calibration stars, one set of scored stars."""
    if not 1 <= probes <= 14:
        raise ValueError("the donated row needs a free calibration slot")
    if type(scoring_repeats) is not int or scoring_repeats < 1:
        raise ValueError("expected a positive number of scored frame groups")
    if frequency_votes and (marker_rows is not None or scoring_repeats != 1):
        raise ValueError("the frequency-vote fixture uses its two registered occurrence profiles")
    marker_source = old_clauses(False if frequency_votes else swapped) if marker_rows is None else marker_rows
    frames, marker_checks, original_indices, original_owner = triangle_inventory(marker_source, 3726,
                                                                                 include_owners=True)
    owner, bad_bit, records, occurrences = donation_records(frames, choose_center, select_rows)
    last = max(abs(v) for frame in frames for v in frame)
    first_new = last + 1
    checks = 0
    heavy = [[], []]
    legal = {}

    def fresh(row, side, query=owner):
        nonlocal last
        last += 2
        edge = last-1, last
        hole = tuple(int(v < 0) for v in row)
        axis = tuple(map(abs, row)).index(query)
        # Three independent frozen tags extend this moving chart to four copies.
        # Functions depend on the moving tag only. The other 7^3 labels are spectators.
        legal[edge] = tuple((z[axis], int(z[axis] == side)) for z in product((0,1),repeat=3)
                            if z != hole)
        assert {difference for _, difference in legal[edge]} == {0, 1}
        return edge

    def certify(edge, side):
        nonlocal checks
        a, b = edge
        key = abs(a), abs(b)
        assert key in legal
        for value, difference in legal[key]:
            assert value != side or difference ^ (a < 0) ^ (b < 0)
            checks += 1

    def pack(banks):
        result = tuple(v for arm in banks for edge in arm for v in edge)
        assert len(result) == len(set(map(abs, result))) == 60
        return result

    cal = []
    for i, (row, (donor_bank, donor)) in enumerate(records):
        side = bad_bit ^ i
        opposite = 1 ^ side
        banks = [[], []]
        banks[donor_bank].append(donor)
        for _ in range(probes):
            a, b = fresh(row, side)
            heavy[side].append((a, b))
            banks[opposite].append((a, -b))
        for s, arm in enumerate(banks):
            while len(arm) < 15:
                arm.append(fresh(row, s))
            for edge in arm:
                if edge != donor:
                    certify(edge, s)
        result = pack(banks)
        cal.extend((result, tuple(-v for v in result)))
        while len(heavy[side]) < 15:
            heavy[side].append(fresh(row, side))
    # Distinct nonzero mod-2 linear forms on five bits give pairwise independent
    # simultaneous row reversals. Complement every complete frame as in the source.
    scored = []
    for signs in range(32):
        banks = [[], []]
        for s, arm in enumerate(heavy):
            for j, edge in enumerate(arm):
                factor = (-1)**((signs & (1+15*s+j)).bit_count() % 2)
                signed = tuple(v*factor for v in edge)
                certify(signed, s)
                banks[s].append(signed)
        frame = pack(banks)
        scored.extend((frame, tuple(-v for v in frame)))
    # Give each new name its own unused legal index, including pads. A donated
    # occurrence reuses the original pair with its original indices.
    total_indices = original_indices+last-first_new+1
    if frequency_votes:
        true_counts = Counter(old_clauses(swapped))
        votes = []
        for row in sorted(occurrences):
            query = min(map(abs, row))
            donor_bank, donor = occurrences[row][0][query]
            banks = [[], []]
            banks[donor_bank].append(donor)
            for s, arm in enumerate(banks):
                while len(arm) < 15:
                    pair = fresh(row, s, query)
                    certify(pair, s)
                    arm.append(pair)
            # Each permitted occurrence generates the same signed pair of frames.
            # Only this producer knows the old query names. The reader sees their
            # literal multiplicity and the one triangle edge shared with its owner.
            actual = tuple(sorted((original_owner[abs(v)-1]*(1 if v<0 else -1) for v in row), key=abs))
            frame = pack(banks)
            assert true_counts[actual] >= 1
            votes.extend((frame, tuple(-v for v in frame))*true_counts[actual])
        assert len(votes) == 30
        # Each of the nine distinct *unsigned* scopes has a fresh local index range.
        # Different scopes may reuse indices; the same 58 indices suffice on each.
        assert len({tuple(map(abs, row)) for row in occurrences}) == len(occurrences)
        total_indices += 58
        frames = frames + cal + scored*2 + votes
    else:
        frames = frames + cal + scored*scoring_repeats
    assert total_indices <= 512
    return tuple(frames), (marker_checks, checks, total_indices, owner)


def literal_loss(rows, values):
    assert set(values) == {abs(v) for row in rows for v in row}
    assert all(b in (0, 1) for b in values.values())
    return sum(all(values[abs(v)] == (v<0) for v in row) for row in rows)


def switched_source(frames, copies, *, switch_pivots=True):
    if copies == 1:
        ordinary = ordinary_rows(tuple(enumerate(frames)))
    else:
        from repeated_star_parities_in_the_signed_socket_lift import SocketLift
        lift = SocketLift(frames, copies, 2*copies, Random(90371), by_sign=True)
        ordinary = ordinary_rows(tuple(lift.materialize()))
    rng = Random(27415)
    names = {abs(x) for row in ordinary for x in (row if switch_pivots else row[1:])}
    switches = {v for v in sorted(names) if rng.getrandbits(1)}
    return [tuple(-x if abs(x) in switches else x for x in row) for row in ordinary]


def verify(swapped, copies=1):
    frames, support = diagnostic_frames(swapped)
    raw = switched_source(frames, copies)
    pivots = len(raw)//30
    reports = []
    for decorated in (False, True):
        native = printed_rows(raw, decorated)
        result = numbered_occurrence_comparison(native)
        assert result is not None
        counts = result.packet.counts
        old = {rule: sum(n for row,n in counts.items() if all(center[abs(v)] == (v<0) for v in row))
               for rule, center in result.centers.items()}
        costs = {}
        for rule, outputs in result.readouts.items():
            cost = tuple(literal_loss(native, word) for word,_ in outputs)
            assert cost == tuple(c for _, c in outputs)
            costs[rule] = cost
        assert sum(counts.values()) == 15 and len(counts) == 9
        assert costs["matched"] == (0, 0)
        if swapped:
            assert result.centers["weighted"] == result.centers["distinct"]
        else:
            assert costs["weighted"] == (0, 0)
        assert 16*min(costs["distinct"]) > 45*pivots
        if copies == 1:
            assert costs["distinct"] == (328, 328)
            assert traced_public_read(native) == (0, (1,0,0,0,0,0))
            previous = numbered_bank_pair(native)
            assert tuple(literal_loss(native, w) for w in previous.words) == previous.costs
            assert previous.costs == ((0,0) if swapped else (1,1))
        reports.append((len(native), result.length, old, costs))
    return pivots, support, reports


if __name__ == "__main__":
    for swapped in (False, True):
        print("Complete acquired majority and matched words", swapped, verify(swapped), flush=True)
