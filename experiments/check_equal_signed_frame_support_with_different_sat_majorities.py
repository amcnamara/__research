"""Check two measured SAT inputs with identical signed-frame support and different votes."""

from collections import Counter, defaultdict
from random import Random

from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from check_punctured_endpoint_counts_on_signed_sat_prints import traced_public_read
from check_weighted_majority_on_one_joined_signed_sat_print import (
    diagnostic_frames, literal_loss, switched_source,
)
from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from high_girth_tables_for_balanced_pivot_sources import optimal_word, ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native, record_source
from reading_signed_sat_multiplicities_with_two_calibrated_banks import (
    exterior_at_local_labels, numbered_occurrence_comparisons, read_packet,
)
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def signed_templates(record):
    """Discard just the pivot ID and keep all sixty signed exterior literals in bank order."""
    return Counter(tuple((p < 0, a, b) for p, a, b in record.rows[30*i:30*(i+1)])
                   for i in range(len(record.stars)))


def replay(native, *, inspect_old=True, keep_weighted=None):
    record, _ = record_from_native(native)
    candidates = list(numbered_occurrence_comparisons(native))
    assert candidates
    if keep_weighted is not None:
        first_word = candidates[0].readouts["weighted"][0][0]
        keep_weighted.update({abs(v): first_word[abs(v)] for _,a,b in record.rows for v in (a,b)})
    checked = []
    for result in candidates:
        counts = result.packet.counts
        votes = result.packet.frequency_votes
        assert len(counts) == 9 and sum(counts.values()) == 15
        if votes:
            scale = sum(votes.values()) // 15
            assert votes == Counter({row: scale*n for row,n in counts.items()})
        scores = {key: tuple(literal_loss(native, w) for w, _ in result.readouts[key])
                  for key in result.centers}
        assert all(scores[key] == tuple(c for _,c in result.readouts[key]) for key in scores)
        checked.append((result.length, counts, votes, scores))
    trace = traced_public_read(native) if inspect_old else None
    return signed_templates(record), checked, trace


def fixed_support_pair():
    reports = []
    spectra = []
    all_counts = []
    exteriors = {}
    for swapped in (False, True):
        frames, meta = diagnostic_frames(swapped, frequency_votes=True)
        raw = switched_source(frames, 1, switch_pivots=False)
        if not swapped:
            damaged = record_source(ordinary_rows(tuple(enumerate(frames+frames[-2:]))))
            stars = {s.pivot: damaged.rows[30*i:30*(i+1)] for i,s in enumerate(damaged.stars)}
            coords = {abs(v): (abs(v),0) for _,a,b in damaged.rows for v in (a,b)}
            try:
                read_packet(stars, coords)
            except ValueError as exc:
                assert "count" in str(exc)
            else:
                raise AssertionError("an extra observation pair should violate the old degree equations")
        reports_here = []
        for decorated in (False, True):
            native = printed_rows(raw, decorated)
            here = {}
            support, charts, trace = replay(native, keep_weighted=here)
            assert sum(support.values()) == len(frames) == 180
            assert trace == (0, (1, 0, 0, 0, 0, 0))
            expected = {"weighted": (654,654) if swapped else (0,0), "distinct": (654,654), "matched": (0,0)}
            assert [k for k, _, _, _ in charts] == [None, 1]
            assert all(scores == expected for _, _, _, scores in charts)
            assert all(votes for _, _, votes, _ in charts)
            first = charts[0]
            if decorated:
                assert spectra[-1] == support and all_counts[-1] == first[1]
            else:
                spectra.append(support)
                all_counts.append(first[1])
            if not swapped:
                exteriors[decorated] = here
            else:
                record, _ = record_from_native(native)
                stars = {s.pivot: record.rows[30*i:30*(i+1)] for i,s in enumerate(record.stars)}
                identity = {abs(v):abs(v) for c in native for v in c}
                for flip in (0,1):
                    transferred = {v:b^flip for v,b in exteriors[decorated].items()}
                    word, cost = complete_literal_word(native, record.rows, decorated, identity, stars, transferred)
                    assert literal_loss(native, word) == cost == 0
            reports_here.append((len(native), [k for k, _, _, _ in charts], first[-1], trace))
        reports.append((meta, reports_here))
    first, second = spectra
    assert first.keys() == second.keys() and first != second
    changed = [t for t in first if first[t] != second[t]]
    assert len(changed) == 12 and all(abs(first[t]-second[t]) == 2 for t in changed)
    counts, swapped_counts = all_counts
    assert counts.keys() == swapped_counts.keys()
    assert sorted((counts[c],swapped_counts[c]) for c in counts) == [(1,1)]*3 + [(1,3)]*3 + [(3,1)]*3
    return len(first), len(changed), reports


def split_occurrence_names(frames):
    """Four consecutive copies make the hidden split observable first across the middle seam."""
    incident = defaultdict(set)
    for i, frame in enumerate(frames):
        for x in frame:
            incident[abs(x)].add(i)
    # The original nine marker prototypes each expose their occurrence vertices
    # to multiple different selectors; unique padding names cannot qualify.
    selected = []
    covered = set()
    for name in sorted(incident):
        inside = {i//2 for i in incident[name] if i < 18}
        if len(inside) >= 2 and incident[name].isdisjoint(covered):
            selected.append(name)
            covered.update(incident[name])
    assert len(selected) >= 3
    twins = {name: max(incident)+j for j,name in enumerate(selected,1)}
    expanded = []
    for frame in frames:
        other = tuple((-1 if x<0 else 1)*twins.get(abs(x), abs(x)) for x in frame)
        expanded.extend((frame, frame, other, other))
    raw = ordinary_rows(tuple(enumerate(expanded)))
    rng = Random(27415)
    switches = {v for v in sorted({abs(x) for row in raw for x in row}) if rng.getrandbits(1)}
    return [tuple(-x if abs(x) in switches else x for x in row) for row in raw], selected


def hidden_split():
    frames, _ = diagnostic_frames(False)
    raw, split = split_occurrence_names(frames)
    assert len(record_source(raw).stars) == 344
    reports = []
    for decorated in (False, True):
        native = printed_rows(raw, decorated)
        _, charts, _ = replay(native, inspect_old=False)
        assert all(k not in (None,1,2) for k, _, _, _ in charts)
        assert any(k == 4 for k, _, _, _ in charts)
        for _, _, _, scores in charts:
            assert scores["weighted"] == scores["matched"] == (0,0)
            assert min(scores["distinct"])*16 > 45*344
        reports.append((len(native), [(k,s) for k, _, _, s in charts]))
    return len(split), reports


def regular_rank_control():
    """Check the raw full-block hypothesis before charging any physical sampling result to it."""
    frames, _ = diagnostic_frames(False)
    types = len({abs(v) for frame in frames for v in frame})
    reports = []
    for length in (4,32):
        raw = switched_source(frames, length)
        source = record_source(raw)
        sites = {abs(v) for _,a,b in raw for v in (a,b)}
        stars = {s.pivot: source.rows[30*i:30*(i+1)] for i,s in enumerate(source.stars)}
        observed = list(full_block_quotients(source, (length,)))
        if length == 4:
            assert len(sites)-types > len(frames)*(length-1)
            assert not observed
            reports.append((length, len(sites), types, "insufficient rank"))
            continue
        (k, quotient), = observed
        packet = read_packet(stars, quotient.coordinates)
        costs = []
        for old in (majority_word(packet.counts.elements()), majority_word(packet.counts)):
            values = exterior_at_local_labels(packet, old)
            bits = {v: values[quotient.coordinates[v][0]] ^ quotient.coordinates[v][1] for v in sites}
            losses = []
            for flip in (0,1):
                word = optimal_word(raw, {v:x^flip for v,x in bits.items()})
                losses.append(literal_loss(raw, word))
            costs.append(tuple(losses))
        assert costs[0] == (0,0) and 16*min(costs[1]) > 45*len(stars)
        reports.append((k, len(sites), types, costs))
    return reports


if __name__ == "__main__":
    print("Unchanged signed templates and their observed frequency changes", fixed_support_pair(), flush=True)
    print("Hidden occurrence names on the two literal prints", hidden_split(), flush=True)
    print("Regular signed sockets, true block counts and raw costs", regular_rank_control(), flush=True)
