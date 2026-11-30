"""Reconstruct the signed test and check both archived named assignments by direct clause evaluation."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from random import Random

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import native_from_selected
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_one_positive_seed_and_named_horn_words import parity_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from one_positive_seed_in_the_signed_sat_ring import acquire_horn_heads, three_branch_parent


def record_signed_word(printed, bits, expected_loss=0):
    maximum = max(bits)
    packed = bytearray((maximum+7)//8)
    for site, value in bits.items():
        packed[(site-1)//8] |= value << ((site-1) % 8)
    decoded = {abs(v): packed[(abs(v)-1)//8] >> ((abs(v)-1) % 8) & 1 for row in printed for v in row}
    assert decoded == bits and literal_score(printed, decoded) == expected_loss
    literal_bytes = "".join(" ".join(map(str, row))+" 0\n" for row in printed).encode()
    return dict(clauses=len(printed), max_site=maximum, sites=len(bits), unsatisfied=expected_loss,
                signed_clause_sha256=sha256(literal_bytes).hexdigest(), word_hex=packed.hex())


def record_named_words(clauses, ordinary, seed):
    result = {}
    expected = literal_score(clauses, ordinary)
    for decorated in (False, True):
        _, _, blocks = print_native(clauses, decorated)
        printed, names = transformed([r for block in blocks for r in block], Random(seed+decorated))
        native = lift_named_word(clauses, ordinary, decorated)
        bits = {abs(w): native[v] ^ (w < 0) for v, w in names.items()}
        result["decorated" if decorated else "bare"] = record_signed_word(printed, bits, expected)
    return result


def certificates():
    variables = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6)]
    good = parity_rows(variables, (0, 1, 0, 1))
    bad = parity_rows(variables, (1, 1, 0, 1))
    parent = three_branch_parent((bad, good, bad))
    received, _ = disguise(encode(parent).rows, 15893)
    _, (_, labels, switched, d), _ = acquire_horn_heads(Counter(received))
    assert d == 0
    return native_from_selected(received, labels, switched, score=record_named_words)[-1]


if __name__ == "__main__":
    path = Path(__file__).with_name("one_seed_horn_native_words.json")
    got = certificates()
    assert got == json.loads(path.read_text())
    for which, entry in got.items():
        print(which, entry["sites"], entry["clauses"], entry["unsatisfied"], entry["signed_clause_sha256"])
