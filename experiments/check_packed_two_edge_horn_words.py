"""Score the saved bits directly against regenerated literal bags, independently of the matching reader."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from random import Random

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_named_horn_regions_at_growing_boundary_arity import switched
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_pair_conflict_matchings_and_the_original_horn_words import binary_source
from check_sat_loss_at_five_row_junctions import print_native
from check_signed_ring_loss_on_two_scope_sat_reductions import scopes
from check_unconditioned_three_occurrence_native_sources import transformed
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from guarded_cubic_matching_hosts_for_positive_horn_conflicts import guarded_host
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from one_positive_seed_in_the_signed_sat_ring import acquire_regional_horn_heads, split_work


def check_bits(rows, saved, fmt):
    words = [bytes.fromhex(saved[policy][fmt]["word_hex"]) for policy in ("qhorn","matching")]
    counts = [0,0]
    used = set()
    digest = sha256()
    for row in rows:
        digest.update((" ".join(map(str,row))+" 0\n").encode())
        used.update(map(abs,row))
        for i,word in enumerate(words):
            for lit in row:
                byte,bit = divmod(abs(lit)-1,8)
                if (word[byte] >> bit) & 1 == (lit > 0):
                    break
            else:
                counts[i] += 1
    for i,policy in enumerate(("qhorn","matching")):
        entry = saved[policy][fmt]
        assert (digest.hexdigest(),len(rows),max(used),len(used),counts[i]) == (
            entry["signed_clause_sha256"],entry["clauses"],entry["max_site"],entry["sites"],entry["unsatisfied"])
        assert len(words[i]) == (max(used)+7)//8
    return tuple(counts)


def direct_checks(sign, saved, *, paired_cuts=False, source_builder=None, expected_raw=None):
    formula = binary_source(2,sign)
    source = source_builder(formula) if source_builder else guarded_host(formula,paired_cuts=paired_cuts)
    tables,_ = mandatory_requests(source.requests)
    work = table_rows(switched(tables,52713)[0])
    raw,_ = disguise(encode(split_work(work)).rows,69921+sign)
    result = {"raw":check_bits(raw,saved,"signed_ring")}
    # The selected packet is determined by the earlier q-Horn policy. Its
    # original clause labels are sufficient to regenerate the printing randomness.
    _,(schedule,labels,switches,_),_ = acquire_regional_horn_heads(Counter(raw),modes=True)
    missing,_ = check_choices(raw,schedule,switches,labels)
    corners = {tuple(v-1 for v in scope):h for scope,h in labels.items()}
    def check_prints(clauses, _baseline_assignment, seed):
        for decorated,fmt in ((False,"bare"),(True,"decorated")):
            _,_,blocks = print_native(clauses,decorated)
            rows,_ = transformed([r for b in blocks for r in b],Random(seed+decorated))
            result[fmt] = check_bits(rows,saved,fmt)
    physical(scopes(raw),[corners]*2,16,896,3,target=min(missing)-1,score=check_prints)
    if expected_raw is None:
        expected_raw = 120 if paired_cuts else 96
    assert result == {"raw":(expected_raw,0),"bare":(24,0),"decorated":(24,0)}
    return result


if __name__ == "__main__":
    archive = json.loads(Path(__file__).with_name("conflict_pair_horn_native_words.json").read_text())
    for sign in (1,-1):
        print("Direct signed-clause scores from the stored words",sign,direct_checks(sign,archive[str(sign)]))
