"""Replay sparse and cycle-completed two-layer counts on both numbered SAT formats."""

import gc
from contextlib import ExitStack
from fractions import Fraction
from hashlib import file_digest
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import charged_quartet_cuts_on_expanding_sat_sources as numbered
import common_index_registers_on_weighted_sat_endpoint_files as panel
import reading_a_projected_sat_hole_pair_after_rank_deletion as projected
import reading_six_placements_of_signed_sat_endpoint_records as charts
import reading_union_labels_on_punctured_folded_sat_scopes as union
import scoring_ranked_sat_endpoint_counts_after_the_numbered_incumbent as dispatch
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_punctured_endpoint_counts_on_signed_sat_prints import two_domain_graph
from check_signed_sat_counts_without_the_retained_name_matcher import forbid_matched_entries
from check_six_raw_index_placements_on_weighted_sat_hole_pairs import FILE_DIGESTS,literal_scores,verify_received
from choosing_pivot_polarities_before_exterior_pairs import forest_word
from identifying_left_queries_from_opposite_folded_banks import bank_scopes,consistent
from reading_folded_sat_unions_by_ranked_bank_degrees import fixed_cut_patterns,ranked_bank_cut
from reading_signed_counts_from_punctured_sat_banks import endpoint_weights
from reading_signed_sat_occurrences_from_one_ranked_cut import balanced_endpoint_mass
from three_index_charts_on_signed_sat_endpoint_counts import indexed_hole_chart


NOISY_DIGESTS = {
    2: ('672b1a5b638863db4fbdf85cefa0aa68712c0d6d76fc961e873df93397145952',
        '50a2bccb991976b358944dd22e7b2a037e1e0f655a98b5ffdc270651c554df42'),
    3: ('b731a2526c133809a3cba7ea3b9746f9e706b67e882a80690e3dd9ff78dc370b',
        '8b525642d6db36ea89c8ad751982b60fcba45a1aa8e0aa04dc8b420b9d4649d9'),
}


def four_extra_records(read,packet,first_count):
    """After the blind call, ablate the new proper records in its one-pair law."""
    sparse,_,_ = two_domain_graph(with_matching_probes=True,with_index_chart=True)
    observed = sorted((j,side,e) for j,arms in enumerate(packet.support) for side,arm in enumerate(arms)
                      for e in arm-sparse[1][j][side])
    assert len(observed) == 4 and all((j,side)==(0,0) for j,side,_ in observed)
    clones = {(base,read.colors[v]):(v,phase) for v,(base,_,phase) in packet.core.items()}
    def orders(edge):
        a,b,h = edge
        tokens = []
        for i in (0,1):
            x,g = clones[a,i]
            y,k = clones[b,1-i]
            tokens.append((*sorted((x,y)),h^g^k))
        return frozenset(tokens)
    codes = [orders(e) for _,_,e in observed]
    original = [tuple(frozenset(e for s in arm for e in orders(s)) for arm in t) for t in packet.support]
    whole = original[0][0]
    unique = [(p,b) for p in read.laws for b,arm in enumerate(p) if arm == whole]
    (key,side), = unique
    status = Counter()
    for keep in product((0,1),repeat=4):
        omitted = frozenset(e for bit,twice in zip(keep,codes,strict=True) if not bit for e in twice)
        arms = list(key)
        arms[side] = arms[side]-omitted
        partial_law = dict(read.laws)
        selected = partial_law.pop(key)
        assert not omitted.intersection(selected[side])
        partial_law[tuple(arms)] = selected
        try:
            seen = projected.projected_hole_pair(partial_law,layers=2)
        except ValueError as err:
            reason = str(err)
            assert reason in ('single-pair chart has 28 common labels and 32 in the union',
                              'rounded signed multiplicities do not give old degree five')
        else:
            order = {}
            for j,arms_read in enumerate(seen.banks):
                a,b = map(frozenset,arms_read)
                matches = [(i,packet.flips[i]^g) for i,arms_true in enumerate(original) for g in (0,1)
                           if a <= arms_true[g] and b <= arms_true[1^g]]
                order[j], = matches
            measured = {sum((int(v<0)^order[abs(v)-1][1]) << order[abs(v)-1][0] for v in row):n
                        for row,n in seen.counts.items()}
            assert measured == {0:first_count,7:5-first_count}
            reason = 'both counts'
        status[sum(keep),reason] += 1
    assert status[0,'single-pair chart has 28 common labels and 32 in the union'] == 1
    assert status[1,'both counts'] == 2 and sum(n for (_,s),n in status.items() if s=='both counts') == 12
    return status


def sparse_endpoint_obstruction(laws):
    """Find the only visible missing triple, then price it and its opposite from raw received slots."""
    banks,scopes = bank_scopes(laws)
    (sites,indices,arms), = scopes
    assert len(sites) == 514 and len(indices) == len(banks) == 5
    cut = ranked_bank_cut(sites,arms,2)
    def active(label):
        return (e for pair,b in zip(arms,label,strict=True) for e in pair[b])
    choices = set(product(range(2),repeat=5))
    uncut = {z for z in choices if consistent(active(z),sites) is not None}
    labels,_ = fixed_cut_patterns(sites,arms,cut.removed,64,32)
    assert len(cut.removed) == 6 and len(uncut) == 28 and labels == choices
    triples = []
    for triple in combinations(range(5),3):
        missing = set(product(range(2),repeat=3))-{tuple(z[j] for j in triple) for z in uncut}
        if len(missing) == 1:
            triples.append((triple,missing.pop()))
    (moving,hole), = triples
    readings = []
    for point in (hole,tuple(1-b for b in hole)):
        row = dict(zip(moving,point,strict=True))
        label = tuple(row.get(j,0) for j in range(5))
        at_sites = []
        for j in moving:
            key = tuple(map(frozenset,banks[indices[j]]))
            law = laws[key][0] if key in laws else laws[key[::-1]][1]
            weights = endpoint_weights(law)
            at_sites.append(1-balanced_endpoint_mass(sites,active(label),weights,cut.removed))
        assert len(set(at_sites)) == 1
        readings.append(at_sites[0])
    return tuple(readings)


def check_file(path,packet,k,decorated,cycles):
    with Path(path).open('rb') as stream:
        digest = file_digest(stream,'sha256').hexdigest()
    assert digest == (NOISY_DIGESTS[k] if cycles else FILE_DIGESTS[True,k])[decorated]
    samples,failures = [],[]
    def measured(laws,*,layers):
        assert layers == 2
        samples.append(laws)
        try:
            return projected.projected_hole_pair(laws,layers=layers)
        except ValueError as err:
            failures.append(str(err))
            raise
    with ExitStack() as stack:
        forbid_matched_entries(stack)
        binary = stack.enter_context(patch.object(union,'named_two_sat',wraps=union.named_two_sat))
        divs = stack.enter_context(patch.object(numbered,'full_block_quotients',wraps=numbered.full_block_quotients))
        scan = stack.enter_context(patch.object(panel,'one_panel',wraps=panel.one_panel))
        count = stack.enter_context(patch.object(projected,'fixed_cut_occurrences',wraps=projected.fixed_cut_occurrences))
        stack.enter_context(patch.object(charts,'projected_hole_pair',measured))
        decision = dispatch.measured_count_file(path,4,alphabet=60,compare_retained=False,count_layers=2)
    assert binary.call_count == 2 and divs.call_count == 0 and scan.call_count == 1
    _,slots,fresh = scan.call_args.args
    assert len(set(q for arm in slots for _,a,b in arm for q in (a,b))) == 40 and fresh == ((0,1),)
    assert len(samples) == 1 and count.call_count == int(cycles)
    num = 2956 if cycles else 2952
    assert sum(len(s) for pair in samples[0] for s in pair) == 2*num
    native = decision.native
    assert native.decorated == decorated and len(native.raw.stars) == 59698+48*cycles
    # A separate comparison may now open a third pair. The primary call above has already returned.
    reference = charts.read_six_placements(native,alphabet=60,count_layers=3)
    selected = reference.projected.selected
    six = [native.word(reference.exterior(selected),flip,fixed_pivots=reference.pivots(selected)) for flip in (0,1)]
    assert [c for _,c in six] == [0,0]
    forest = forest_word((a,b) for _,a,b in native.raw.rows)
    trees = [native.word(forest,flip) for flip in (0,1)]
    assert [c for _,c in trees] == [0,0]
    checked = [decision.prior,decision.chosen,*six,*trees]
    if cycles:
        assert not failures and decision.method == 'raw two-placement counts'
        read = decision.indexed
        assert len(read.projected.removed) == 6 and len(read.projected.common) == 24 and len(read.projected.union) == 32
        assert len(read.colors) == 771 and len(read.projected.common[read.projected.selected]) == 514
        placements,rival = verify_received(read,packet,(k,5-k),orders=2)
        assert placements == 2*num and len(read.register_types) == 224
        selected = read.projected.selected
        assert selected != rival
        for outer,pivots in ((selected,selected),(rival,selected),(rival,rival)):
            checked.extend(native.word(read.exterior(outer),flip,fixed_pivots=read.pivots(pivots)) for flip in (0,1))
        prices = [c for _,c in checked[-6:]]
        assert prices[0:2] == prices[4:] == [0,0] and min(prices[2:4]) > 0
        assert decision.chosen[1] == 0
        if not decorated:
            print('Sixteen ablations on one received pair',sorted(four_extra_records(read,packet,k).items()),flush=True)
        info = selected,prices
    else:
        assert decision.method == 'exterior shortcut'
        assert failures == ['single-pair chart has 28 common labels and 32 in the union']
        assert decision.chosen[1] == decision.prior[1] and decision.indexed is None
        prices = sparse_endpoint_obstruction(samples[0])
        assert round(5*prices[0]) == 5-k and round(5*prices[1]) == 0
        assert max(abs(v) for v in (prices[0]-Fraction(5-k,5),prices[1])) < Fraction(1,50)
        info = tuple(map(str,prices))
    n,paid = literal_scores(path,[w for w,_ in checked])
    assert n == len(native.raw.stars)*(750 if decorated else 570) and paid == [c for _,c in checked]
    print('Noisy pair' if cycles else 'Sparse pair',k,digest,'pivots',len(native.raw.stars),'clauses',n,
          'two placement records',2*num,'counts called',count.call_count,'method',decision.method,
          'readout',info,'literal prior/return/triangle/forest/compared orientations',paid,flush=True)
    return info


def run(folder=None,*,cycles):
    with TemporaryDirectory(prefix='two-noisy-indices-') as temp:
        for k in (2,3):
            packet = indexed_hole_chart((k,5-k),all_six=True,joint_registers=True,both_index_arms=cycles)
            raw = packet.ordinary() if folder is None else None
            packet.frames.clear()
            result = []
            for decorated in (False,True):
                if folder is None:
                    path = Path(temp)/'native.i32'
                    write_native(path,raw,decorated)
                else:
                    path = Path(folder)/f'{k}-{int(decorated)}.i32'
                result.append(check_file(path,packet,k,decorated,cycles))
                gc.collect()
            assert result[0] == result[1]


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--sparse-files',type=Path)
    parser.add_argument('--cycle-files',type=Path)
    opts = parser.parse_args()
    gc.disable()
    run(opts.sparse_files,cycles=False)
    run(opts.cycle_files,cycles=True)
