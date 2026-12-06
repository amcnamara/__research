"""Read both signed native formats without a mask dictionary and verify the withheld six placements."""

from collections import Counter,defaultdict
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import charged_quartet_cuts_on_expanding_sat_sources as numbered
import reading_a_projected_sat_hole_pair_after_rank_deletion as projected
import reading_folded_sat_domains_after_support_erasing_trims as retained
import reading_six_placements_of_signed_sat_endpoint_records as raw_reader
import reading_union_labels_on_punctured_folded_sat_scopes as union
import scoring_ranked_sat_endpoint_counts_after_the_numbered_incumbent as dispatch

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_hidden_index_alphabets_on_identical_numbered_sat_clauses import rescore
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from choosing_pivot_polarities_before_exterior_pairs import forest_word,parity_error
from reading_old_sat_signs_from_folded_transition_entropies import signed_transition_entropy
from three_index_charts_on_signed_sat_endpoint_counts import indexed_hole_chart


def verify_received(read,packet,quantities):
    observed_colors = {}
    for v,(base,i,g) in packet.core.items():
        assert observed_colors.setdefault(i,read.colors[v]) == read.colors[v]
    assert len(set(observed_colors.values())) == 3 and set(read.colors) == packet.core.keys()
    old = {}
    for j,arms in enumerate(packet.support):
        old[arms] = j,packet.flips[j]
        old[arms[::-1]] = j,1^packet.flips[j]
    order = {}
    placements = 0
    for j,arms in enumerate(read.projected.banks):
        underlying = []
        for arm in arms:
            orbits = defaultdict(set)
            for x,y,h in arm:
                a,i,g = packet.core[x]
                b,k,t = packet.core[y]
                if a > b:
                    a,b,i,k = b,a,k,i
                orbits[a,b,h^g^t].add((i,k))
            assert all(len(positions) == 6 and all(i != k for i,k in positions) for positions in orbits.values())
            underlying.append(frozenset(orbits))
            placements += sum(map(len,orbits.values()))
        order[j] = old[tuple(underlying)]
        if j in read.projected.moving:
            p = tuple(map(frozenset,arms))
            law = read.laws.get(p) or read.laws[p[::-1]][::-1]
            assert all(abs(signed_transition_entropy(d,keep_relative_sign=False)-1) < 1e-10 for d in law)
    measured = {}
    for row,qty in read.projected.counts.items():
        hole = sum((int(v<0)^order[abs(v)-1][1]) << order[abs(v)-1][0] for v in row)
        measured[hole] = qty
    assert measured == dict(zip((0,7),quantities,strict=True))
    complement_counts = Counter({s:5-k for s,k in read.projected.counts.items()})
    center = majority_word(complement_counts.elements())
    return placements,min(read.projected.common,key=lambda z:(sum(z[j]!=center[j+1] for j in read.projected.moving),z))


def compare(quantities,folder):
    packet = indexed_hole_chart(quantities,all_six=True)
    raw = packet.ordinary()
    assert len(packet.frames) == 59238 and set(packet.injection.values()) == set(range(60))
    packet.frames.clear()
    aligned = []
    for d in (False,True):
        path = Path(folder)/'native.i32'
        digest = write_native(path,raw,d)
        lengths,attempted,rejections = [],[],[]
        original = numbered.full_block_quotients
        def record(source,candidates):
            candidates = tuple(candidates)
            attempted.append(candidates)
            for length,q in original(source,candidates):
                lengths.append(length)
                yield length,q
        def retain(rows,old_word):
            try:
                return retained.retained_primary_word(rows,old_word)
            except ValueError as failure:
                rejections.append(str(failure))
                raise
        with ExitStack() as stack:
            stack.enter_context(patch.object(numbered,'full_block_quotients',record))
            stack.enter_context(patch.object(dispatch,'retained_primary_word',retain))
            signed_match = stack.enter_context(patch.object(retained,'match_signed_links',wraps=retained.match_signed_links))
            binary = stack.enter_context(patch.object(union,'named_two_sat',wraps=union.named_two_sat))
            count = stack.enter_context(patch.object(projected,'fixed_cut_occurrences',wraps=projected.fixed_cut_occurrences))
            panels = stack.enter_context(patch.object(raw_reader,'one_panel',wraps=raw_reader.one_panel))
            # This branch must not run the older signed name matcher, even incidentally.
            stack.enter_context(patch.object(dispatch,'read_three_index_chart',side_effect=AssertionError("matched a mask")))
            decision = dispatch.measured_count_file(path,4,alphabet=60)
        assert decision.method == 'raw six-placement counts' and binary.call_count == 2 and count.call_count == 1
        assert lengths == [1]
        native,read = decision.native,decision.indexed
        assert attempted == [tuple(numbered.block_lengths(len(native.raw.stars)))]
        assert signed_match.call_count == 0 and rejections == ["missing cooccurrences do not define at least three index classes"]
        assert native.decorated == d and read.anchored_carriers == panels.call_count == 8
        placements,rival = verify_received(read,packet,quantities)
        selected = read.projected.selected
        assert selected != rival and len(read.projected.union) == 32 and len(read.projected.common) == 24
        cutoff = 45*len(native.raw.stars)/16
        n,old = rescore(path,decision.prior[0])
        assert old == decision.prior[1] and rescore(path,decision.chosen[0]) == (n,0)
        different = sum(read.exterior(selected)[v] != read.exterior(rival)[v] for v in read.colors)
        compares = []
        for label,fix in ((selected,selected),(rival,selected),(rival,rival)):
            costs = []
            for b in (0,1):
                word,cost = native.word(read.exterior(label),b,fixed_pivots=read.pivots(fix))
                assert rescore(path,word) == (n,cost)
                costs.append(cost)
            compares.append(tuple(costs))
        assert compares[0] == compares[2] == (0,0) and min(compares[1]) > 0
        pairs = [(a,b) for _,a,b in native.raw.rows]
        forest = forest_word(pairs)
        assert parity_error(pairs,forest) > 0
        witness,cost = native.word(forest,0)
        assert cost == 0 and rescore(path,witness) == (n,0)
        print('Signed raw file',digest,'old multiplicities',quantities,'clauses',n,'cutoff',cutoff,
              'prior',old,'selected/stale/recoordinated',compares,'forest',cost,'measured signed placements',
              placements,'raw cut',sorted(read.projected.removed),'changed raw sites',different,
              'selected',selected,'binary/accepted lengths/count/carrier panels',binary.call_count,lengths,count.call_count,panels.call_count,
              'tried divisors',len(attempted[0]),'incumbent rejection',rejections[0],'signed matches',signed_match.call_count,
              'nine full rescored words',flush=True)
        aligned.append((selected,different,old,tuple(compares),placements))
        del read,native,decision,pairs,word,witness
    assert aligned[0] == aligned[1]
    return aligned[0]


if __name__ == '__main__':
    with TemporaryDirectory(prefix='raw-six-signs-') as root:
        a = compare((3,2),root)
        b = compare((2,3),root)
    assert a[0] != b[0]
