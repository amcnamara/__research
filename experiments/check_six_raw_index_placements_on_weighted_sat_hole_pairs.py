"""Read both signed native formats without a mask dictionary and verify the withheld six placements."""

from collections import Counter,defaultdict
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

import charged_quartet_cuts_on_expanding_sat_sources as numbered
import common_index_registers_on_weighted_sat_endpoint_files as joint_reader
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


FILE_DIGESTS = {
    (False,3): ('389bcddd81d4dee330b49336c9c3ae857c03bddc70e5d872550a5eb10f578f4a',
                '28a70df6f0120a217a964f46d4c1b7ff04a48427601786b234ed8a73e33ce4a7'),
    (False,2): ('4c285510f0c8813e0d7f72586621c2ddb6af3989311e6f21f6e4281956897291',
                'f8184cceb5d9b1a9ce1101430079ad1baa72821533d7af629c0de9dcc078a1a9'),
    (True,3): ('3637d33649f401de7e637d6716b43dec837ef78630f111482842d2e716ed1eb1',
               'db25af67de5af88a511765c1d3707a044bd744db9bedf226d1938e51759ec426'),
    (True,2): ('9dbbe3a38c3b4346fc9b1203aa17293847e1d08d8afbcf2cfd5aadceb24fd288',
               'de8faceb5ab69d0123f431fd65c08f323b31412028d2568cdc7b96ea9f6f2cfe'),
}


def literal_scores(path,words):
    """Scan each literal once, keeping one Boolean bit per supplied full assignment."""
    if not 1 <= len(words) <= 15:
        raise ValueError("the literal scan accepts one through fifteen words")
    reference = words[0]
    end = reference.anchor+1+reference.private_bits.size
    present = np.zeros(end,dtype=np.bool_)
    present[reference.source_names] = True
    present[reference.anchor:] = True
    bits = np.zeros(end,dtype=np.uint16)
    for i,word in enumerate(words):
        assert word.anchor == reference.anchor and word.private_bits.shape == reference.private_bits.shape
        assert np.array_equal(word.source_names,reference.source_names)
        bits[word.source_names] |= word.source_bits.astype(np.uint16) << i
        bits[word.anchor] |= word[word.anchor] << i
        bits[word.anchor+1:] |= word.private_bits.ravel().astype(np.uint16) << i
    mask = (1 << len(words))-1
    frequencies = np.zeros(mask+1,dtype=np.int64)
    rows = np.memmap(path,dtype='<i4',mode='r').reshape(-1,3)
    for start in range(0,len(rows),65536):
        panel = rows[start:start+65536]
        names = np.abs(panel.astype(np.int64))
        assert np.all(names > 0) and np.all(names < end) and np.all(present[names])
        satisfied = bits[names] ^ ((panel < 0).astype(np.uint16)*mask)
        failures = mask ^ np.bitwise_or.reduce(satisfied,axis=1)
        frequencies += np.bincount(failures,minlength=mask+1)
    return len(rows),[sum(int(n) for code,n in enumerate(frequencies) if code & (1<<i)) for i in range(len(words))]


def verify_received(read,packet,quantities,*,orders=6):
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
            assert all(len(positions) == orders and all(i != k for i,k in positions) for positions in orbits.values())
            if orders == 2:
                assert all({observed_colors[i],observed_colors[k]} == {0,1}
                           for positions in orbits.values() for i,k in positions)
            underlying.append(frozenset(orbits))
            placements += sum(map(len,orbits.values()))
        order[j] = old[tuple(underlying)]
        if j in read.projected.moving:
            p = tuple(map(frozenset,arms))
            law = read.laws.get(p) or read.laws[p[::-1]][::-1]
            target_entropy = {2:0,6:1}[orders]
            assert all(abs(signed_transition_entropy(d,keep_relative_sign=False)-target_entropy) < 1e-10 for d in law)
    measured = {}
    for row,qty in read.projected.counts.items():
        hole = sum((int(v<0)^order[abs(v)-1][1]) << order[abs(v)-1][0] for v in row)
        measured[hole] = qty
    assert measured == dict(zip((0,7),quantities,strict=True))
    return placements,opposite_count_label(read.projected)


def opposite_count_label(projected):
    complement_counts = Counter({s:5-k for s,k in projected.counts.items()})
    center = majority_word(complement_counts.elements())
    return min(projected.common,key=lambda z:(sum(z[j]!=center[j+1] for j in projected.moving),z))


def compare(quantities,folder, *, joint_registers=False):
    packet = indexed_hole_chart(quantities,all_six=True,joint_registers=joint_registers)
    raw = packet.ordinary()
    assert len(packet.frames) == 59238+460*joint_registers and set(packet.injection.values()) == set(range(60))
    packet.frames.clear()
    aligned = []
    for d in (False,True):
        path = Path(folder)/'native.i32'
        digest = write_native(path,raw,d)
        assert digest == FILE_DIGESTS[joint_registers,quantities[0]][d]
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
            joint = stack.enter_context(patch.object(joint_reader,'one_panel',wraps=joint_reader.one_panel))
            # This branch must not run the older signed name matcher, even incidentally.
            stack.enter_context(patch.object(dispatch,'read_three_index_chart',side_effect=AssertionError("matched a mask")))
            decision = dispatch.measured_count_file(path,4,alphabet=60)
        assert decision.method == 'raw six-placement counts' and binary.call_count == 2 and count.call_count == 1
        assert lengths == [1]
        native,read = decision.native,decision.indexed
        assert attempted == [tuple(numbered.block_lengths(len(native.raw.stars)))]
        assert signed_match.call_count == 0 and rejections == ["missing cooccurrences do not define at least three index classes"]
        assert native.decorated == d and read.anchored_carriers == 8
        assert (panels.call_count,joint.call_count) == ((0,1) if joint_registers else (8,0))
        if joint_registers:
            assert len(read.register_types) == 224
            for emitted,clique in read.register_types.items():
                assert {packet.injection[v] for v in emitted} == {packet.injection[v] for v in clique}
            shared = {packet.injection[v] for arm in read.register_slots for edge in arm for v in edge}
            assert len(shared) == 40 and not shared.intersection(range(3))
            # With one extra index, choose at most one of forty private endpoints in EACH carrier.
            owners = {v:g for g,arms in read.carrier_slots.items() for arm in arms for edge in arm for v in edge}
            assert len(owners) == 320 and set(Counter(owners.values()).values()) == {40}
            masks = Counter(mask for mask,_ in packet.spelling.values())
            assert all(masks[packet.spelling[v][0]] == 1 for v in owners)
            moved = {min(v for v in owners if owners[v] == g) for g in read.carrier_slots}
            alternative = packet.injection | dict.fromkeys(moved,60)
            assert set(alternative.values()) == set(range(61))
            for start in range(0,len(raw),30):
                names = {abs(lit) for _,a,b in raw[start:start+30] for lit in (a,b)}
                assert len({owners[v] for v in names if v in owners}) <= 1
                assert len({alternative[v] for v in names}) == 60
            assert all(60 not in {alternative[q] for q in B} for e,B in read.register_types.items() if moved.intersection(e))
        placements,rival = verify_received(read,packet,quantities)
        selected = read.projected.selected
        assert selected != rival and len(read.projected.union) == 32 and len(read.projected.common) == 24
        cutoff = 45*len(native.raw.stars)/16
        n,old = rescore(path,decision.prior[0])
        assert old == decision.prior[1] and decision.chosen[1] == 0
        checked = [decision.prior,decision.chosen]
        different = sum(read.exterior(selected)[v] != read.exterior(rival)[v] for v in read.colors)
        compares = []
        for label,fix in ((selected,selected),(rival,selected),(rival,rival)):
            costs = []
            for b in (0,1):
                word,cost = native.word(read.exterior(label),b,fixed_pivots=read.pivots(fix))
                checked.append((word,cost))
                costs.append(cost)
            compares.append(tuple(costs))
        assert compares[0] == compares[2] == (0,0) and min(compares[1]) > 0
        pairs = [(a,b) for _,a,b in native.raw.rows]
        forest = forest_word(pairs)
        assert parity_error(pairs,forest) > 0
        witness,cost = native.word(forest,0)
        assert cost == 0
        checked.append((witness,cost))
        assert literal_scores(path,[word for word,_ in checked]) == (n,[cost for _,cost in checked])
        print('Signed raw file',digest,'old multiplicities',quantities,'clauses',n,'cutoff',cutoff,
              'prior',old,'selected/stale/recoordinated',compares,'forest',cost,'measured signed placements',
              placements,'raw cut',sorted(read.projected.removed),'changed raw sites',different,
              'selected',selected,'binary/accepted lengths/count/local panels/joint panels',binary.call_count,lengths,count.call_count,panels.call_count,joint.call_count,
              'tried divisors',len(attempted[0]),'incumbent rejection',rejections[0],'signed matches',signed_match.call_count,
              'nine full rescored words',flush=True)
        aligned.append((selected,different,old,tuple(compares),placements))
        del read,native,decision,pairs,word,witness,checked
    assert aligned[0] == aligned[1]
    return aligned[0]


if __name__ == '__main__':
    with TemporaryDirectory(prefix='raw-six-signs-') as root:
        for joint_registers in (False,True):
            a = compare((3,2),root,joint_registers=joint_registers)
            b = compare((2,3),root,joint_registers=joint_registers)
            assert a[0] != b[0]
