"""Compare the direct public modes with the registered files and audit the original literal words."""

from contextlib import ExitStack
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import charged_quartet_cuts_on_expanding_sat_sources as closest
import reading_folded_sat_domains_after_support_erasing_trims as retained
import reading_six_placements_of_signed_sat_endpoint_records as chart
import reading_union_labels_on_punctured_folded_sat_scopes as parent
import scoring_ranked_sat_endpoint_counts_after_the_numbered_incumbent as packed
from check_all_divisors_of_the_numbered_signed_sat_count_reader import numbered_fixture,received_rows
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_sat_loss_at_five_row_junctions import print_native
from check_six_raw_index_placements_on_weighted_sat_hole_pairs import FILE_DIGESTS,literal_scores,opposite_count_label
from choosing_pivot_polarities_before_exterior_pairs import forest_word
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from reading_old_sat_counts_directly_on_three_index_layers import indexed_count_numbered_word
from three_index_charts_on_signed_sat_endpoint_counts import indexed_hole_chart


def forbid_matched_entries(stack):
    for module,name in ((parent,'retained_numbered_word'),(retained,'match_signed_links'),
                        (packed,'retained_primary_word'),(packed,'read_three_index_chart'),
                        (packed,'ranked_count_primary')):
        stack.enter_context(patch.object(module,name,side_effect=AssertionError("entered the historical matching path")))


def small_native():
    frames = []
    for polarity in range(4):
        frame = tuple(v*(-1 if (polarity >> ((v-1)%2)) & 1 else 1) for v in range(1,61))
        frames.extend((frame,tuple(-v for v in frame)))
    raw = ordinary_rows(tuple(enumerate(frames)))
    for decorated in (False,True):
        _,_,blocks = print_native(raw,decorated)
        printed = [row for block in blocks for row in block]
        with ExitStack() as stack:
            forbid_matched_entries(stack)
            binary = stack.enter_context(patch.object(parent,'named_two_sat',wraps=parent.named_two_sat))
            divisors = stack.enter_context(patch.object(closest,'full_block_quotients',wraps=closest.full_block_quotients))
            word,cost = indexed_count_numbered_word(printed,4,compare_retained=False)
        paid = sum(all(word[abs(lit)] == int(lit<0) for lit in clause) for clause in printed)
        assert 0 < cost == paid and binary.call_count == 2 and not divisors.called
        print('Small direct general entry',len(printed),'clauses, two binary attempts, zero old matches or divisors, literal loss',cost,flush=True)


def earlier_matcher():
    raw = numbered_fixture(1,homogeneous=True)
    for decorated in (False,True):
        printed = received_rows(raw,decorated)
        results = []
        for compare in (True,False):
            with ExitStack() as stack:
                if compare:
                    signed = stack.enter_context(patch.object(retained,'match_signed_links',wraps=retained.match_signed_links))
                else:
                    forbid_matched_entries(stack)
                binary = stack.enter_context(patch.object(parent,'named_two_sat',wraps=parent.named_two_sat))
                word,cost = indexed_count_numbered_word(printed,4,compare_retained=compare)
                matches = signed.call_count if compare else 0
            assert cost == sum(all(word[abs(v)] == int(v<0) for v in row) for row in printed)
            assert binary.call_count == 2 and (matches > 0) == compare
            results.append((cost,matches))
        print('Previously matched input',len(printed),'clauses; comparative and direct (loss,matches)',results,flush=True)


def direct_file(path):
    with ExitStack() as stack:
        forbid_matched_entries(stack)
        binary = stack.enter_context(patch.object(parent,'named_two_sat',wraps=parent.named_two_sat))
        divisors = stack.enter_context(patch.object(closest,'full_block_quotients',wraps=closest.full_block_quotients))
        grouped = stack.enter_context(patch.object(packed,'read_six_placements',wraps=chart.read_six_placements))
        decision = packed.measured_count_file(path,4,alphabet=60,compare_retained=False)
    assert binary.call_count == 2 and not divisors.called and grouped.call_count == 1
    assert decision.method == 'raw six-placement counts' and decision.prior[1] > 0 and decision.chosen[1] == 0
    read = decision.indexed
    label = read.projected.selected
    rival = opposite_count_label(read.projected)
    assert label != rival
    words = [decision.prior[0],decision.chosen[0]]
    expected = [decision.prior[1],0]
    for exterior,pivot,price in ((label,label,0),(rival,label,768),(rival,rival,0)):
        for flip in (0,1):
            word,cost = decision.native.word(read.exterior(exterior),flip,fixed_pivots=read.pivots(pivot))
            assert cost == price
            words.append(word)
            expected.append(price)
    exterior = forest_word([(a,b) for _,a,b in decision.native.raw.rows])
    forest,cost = decision.native.word(exterior,0)
    assert cost == 0
    words.append(forest)
    expected.append(0)
    n,costs = literal_scores(path,words)
    assert costs == expected and len(read.register_types) == 224
    digest = sha256()
    with Path(path).open('rb') as stream:
        for data in iter(lambda:stream.read(1 << 20),b''):
            digest.update(data)
    assert digest.hexdigest() in {FILE_DIGESTS[True,k][decision.native.decorated] for k in (2,3)}
    print('Direct registered file',digest.hexdigest(),n,'clauses; binary/divisors/matched/chart',
          binary.call_count,divisors.call_count,0,grouped.call_count,'prior',decision.prior[1],
          'literal prior/return/selected/stale/recoordinated/forest',costs,'label',label,flush=True)
    return label


if __name__ == '__main__':
    small_native()
    earlier_matcher()
    with TemporaryDirectory(prefix='direct-signed-count-') as root:
        labels = []
        for quantities in ((3,2),(2,3)):
            packet = indexed_hole_chart(quantities,all_six=True,joint_registers=True)
            raw = packet.ordinary()
            del packet
            paired = []
            for decorated in (False,True):
                path = Path(root)/'native.i32'
                write_native(path,raw,decorated)
                paired.append(direct_file(path))
            assert paired[0] == paired[1]
            labels.append(paired[0])
        assert labels[0] != labels[1]
