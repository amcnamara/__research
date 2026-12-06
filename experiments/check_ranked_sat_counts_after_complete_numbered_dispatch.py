"""Pin the actual earlier candidate trace, then change only the isolated pair gauges."""

from collections import Counter, defaultdict
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import charged_quartet_cuts_on_expanding_sat_sources as numbered
import reading_a_projected_sat_hole_pair_after_rank_deletion as projected
import reading_union_labels_on_punctured_folded_sat_scopes as union
import scoring_ranked_sat_endpoint_counts_after_the_numbered_incumbent as dispatch

from check_hidden_index_alphabets_on_identical_numbered_sat_clauses import rescore
from check_packed_numbered_words_on_physical_sat_conflicts import raw_controls, write_native
from check_three_index_sat_hole_counts_on_both_native_prints import DIGESTS, audit_source
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from three_index_charts_on_signed_sat_endpoint_counts import indexed_hole_chart


REPHASED = {
    (3,2): ('6aa7a42b5938c2eee124574614a7e56b5432d974d38fb2a70483b78fb114b47a',
            '8af5d9aa2bb21366636fc407e0cc5f377e39ae510726456b42ef0291285a66bd'),
    (2,3): ('28a9001f652ea940ae54506c60d814f0c1c4af115b07879469198653510a4976',
            '02f6c543644151c7acc5dc3e6c22176b1dabd2599a56aae950766ed271c4ac97'),
}


def equal_padding(rows):
    links = defaultdict(set)
    for _,a,b in rows:
        x,y = abs(a),abs(b)
        links[x].add(y)
        links[y].add(x)
    flips = {max(abs(a),abs(b)) for _,a,b in rows if (a<0) != (b<0)
             and len(links[abs(a)]) == len(links[abs(b)]) == 1}
    return [(p,-a if abs(a) in flips else a,-b if abs(b) in flips else b) for p,a,b in rows],flips


def traced(path, *, alphabet=61):
    asked,accepted,counts,errors = [],[],Counter(),Counter()
    original_quotients = numbered.full_block_quotients
    original_old = dispatch.retained_primary_word
    def quotients(source,lengths):
        asked.extend(lengths)
        for length,q in original_quotients(source,lengths):
            accepted.append(length)
            yield length,q
    def old(rows,rule):
        counts['old'] += 1
        try:
            return original_old(rows,rule)
        except ValueError as err:
            errors[str(err)] += 1
            raise
    with ExitStack() as patches:
        patches.enter_context(patch.object(numbered,'full_block_quotients',quotients))
        patches.enter_context(patch.object(dispatch,'retained_primary_word',old))
        binary = patches.enter_context(patch.object(union,'named_two_sat',wraps=union.named_two_sat))
        fixed = patches.enter_context(patch.object(projected,'fixed_cut_occurrences',wraps=projected.fixed_cut_occurrences))
        result = dispatch.measured_count_file(path,4,alphabet=alphabet)
        counts['binary'] = binary.call_count
        counts['fixed'] = fixed.call_count
    return result,asked,accepted,counts,errors


def compare(qty,root):
    packet = indexed_hole_chart(qty)
    original = packet.ordinary()
    recoded,flips = equal_padding(original)
    assert len(flips) == 187 and not (set(packet.core) & flips)
    cutoff = 45*len(packet.frames)/16
    for changed,raw in enumerate((original,recoded)):
        gap = []
        for decorated in (False,True):
            path = Path(root)/'native.i32'
            digest = write_native(path,raw,decorated)
            assert digest == (REPHASED if changed else DIGESTS)[qty][int(decorated)]
            result,asked,accepted,counts,errors = traced(path)
            assert result.method == 'three-index endpoint counts' and result.chosen[1] == 0
            audit_source(packet,result.indexed,qty)
            assert counts == {'binary':2,'old':1,'fixed':1} and len(asked) == 12 and accepted == [1]
            assert errors == {'missing cooccurrences do not define at least three index classes':1}
            n,prior_cost = rescore(path,result.prior[0])
            assert prior_cost == result.prior[1] and rescore(path,result.chosen[0]) == (n,0)
            expected_costs = (37575,91756) if qty == (3,2) else (37598,91745)
            assert prior_cost == expected_costs[changed] and (prior_cost > cutoff) == bool(changed)
            # The original all-pair forest also opposes every isolated pad. The incumbent
            # stringently checks whether it opposes every target before scoring it.
            pairs = [(a,b) for _,a,b in result.native.raw.rows]
            forest = forest_word(pairs)
            errors_paid = parity_error(pairs,forest)
            assert errors_paid > 0
            for f in (0,1):
                word,cost = result.native.word(forest,f)
                assert cost == 0 and rescore(path,word) == (n,0)
            print('weights',qty,'padding rephased',bool(changed),'flips',len(flips) if changed else 0,
                  'SHA256',digest,'native incumbent/new',prior_cost,0,'threshold',cutoff,
                  'forest parity errors',errors_paid,'scored forest 0/0','divisors',asked,'accepted',accepted,
                  'actual binary/old/fixed',counts['binary'],counts['old'],counts['fixed'],flush=True)
            gap.append((prior_cost,errors_paid))
            del result,word
        assert gap[0] == gap[1]


def early(root):
    for decorated in (False,True):
        path = Path(root)/'small.i32'
        write_native(path,raw_controls(),decorated)
        result,asked,accepted,counts,errors = traced(path)
        assert result.method == 'constant pivot' and result.chosen[1] == 0
        assert counts == {'binary':1,'fixed':0} and not (asked or accepted or errors)
        assert rescore(path,result.chosen[0])[1] == 0
    print('Small literal inputs stop at the first binary return in both layouts.',flush=True)


if __name__ == '__main__':
    with TemporaryDirectory(prefix='signed-sat-prior-') as root:
        early(root)
        compare((3,2),root)
        compare((2,3),root)
