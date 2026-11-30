"""Score a signed direct split and compare conflicting nominations on its complete cubic source."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices, native_from_selected
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_named_one_seed_horn_certificates import record_named_words, record_signed_word
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from many_retained_horn_heads_on_a_direct_signed_split import cubic_work, lift_split_work, rounded_split_work, shore_heads
from one_positive_seed_in_the_signed_sat_ring import acquire_horn_heads, read_ring, split_work
from projected_clause_labels_on_the_compact_sat_source import tuple_price_enclosure


def conflict_covers():
    edges = list(combinations(range(4), 2))
    near = [[j for j, e in enumerate(edges) if v in e] for v in range(4)]
    tests = 0
    for chosen in product(*near):
        bad_edges = [e for j, e in enumerate(edges) if (j == chosen[e[0]]) != (j == chosen[e[1]])]
        cover = min(mask.bit_count() for mask in range(16)
                    if all(any(mask >> v & 1 for v in e) for e in bad_edges))
        optimum = min(sum(any((mask >> j & 1) != (j == chosen[v]) for j in near[v]) for v in range(4))
                      for mask in range(64))
        assert cover == optimum
        tests += 64
    return tests


def direct_cycle_controls(side):
    work = cubic_work(side, opposed=True)
    n = 2*side**2
    split = split_work(work)
    rings = encode(split)
    # Even B columns absorb three orientations, odd B columns have a cycle and leaves.
    witness = {}
    for i, j in product(range(side), repeat=2):
        for k in range(3):
            column = (i+(k == 1)) % side
            witness[1+3*(side*i+j)+k] = int(column % 2 and k != 0)
    value = lift_split_work(work, witness)
    assert rounded_split_work(work, value) == witness
    assert loss(work, witness) == loss(split, value) == n//4
    raw = rings.extend(value)
    assert loss(rings.rows, raw) == n//4
    comparisons = 0
    rng = Random(75217+side)
    for moves in (1, 3, 9, len(value)//20):
        for _ in range(24):
            broken = value.copy()
            for v in rng.sample(sorted(value), moves):
                broken[v] ^= 1
            rounded = rounded_split_work(work, broken)
            assert loss(work, rounded) <= 2*loss(split, broken)
            assert n <= 8*loss(split, broken)
            perturbed = rings.extend(broken)
            for v in rng.sample(sorted(perturbed), moves):
                perturbed[v] ^= 1
            assert n <= 16*loss(rings.rows, perturbed)
            comparisons += 1
    return n, len(work), len(split), len(rings.rows), n//4, comparisons


def signed_print(side, *, named=False):
    work = cubic_work(side)
    parent = split_work(work)
    negative = split_work(cubic_work(side, opposed=True))
    assert [tuple(map(abs, r)) for r in parent] == [tuple(map(abs, r)) for r in negative]
    received, _ = disguise(encode(parent).rows, 350145+side)
    opposed, _ = disguise(encode(negative).rows, 350145+side)
    assert [tuple(map(abs, r)) for r in received] == [tuple(map(abs, r)) for r in opposed]
    counts = Counter(received)
    layer = read_ring(counts)
    heads, (pair, lab, sw, d), mode = acquire_horn_heads(counts)
    diff, raw_word = check_choices(received, pair, sw, lab)
    assert len(heads) == len(parent) and not d and not diff and not loss(received, raw_word)
    required, (wrong_pair, corners, switches, q), n = shore_heads(layer, counts)
    wrong, _ = check_choices(received, wrong_pair, switches, corners)
    assert n == 2*side**2 and 2*q == n and len(wrong) == q
    h, (p, a, b, paid), forced_mode = acquire_horn_heads(counts, required_heads=required)
    assert forced_mode == "conflicting direct roots" and paid >= Fraction(n, 12)
    assert len(check_choices(received, p, b, a)[0]) == paid
    assert required <= {row[j] for row, j in zip(layer.old, h)}
    no_heads, (p, a, b, d_no), no_mode = acquire_horn_heads(Counter(opposed))
    no_diff, no_word = check_choices(opposed, p, b, a)
    assert len(no_heads) == len(parent) and no_mode == "inconsistent direct edge source"
    assert len(no_diff) == d_no and loss(opposed, no_word) >= Fraction(n, 16)
    cert = None
    scored = None
    if named:
        cert = native_from_selected(received, lab, sw, score=record_named_words, draw_seed=301598)[-1]
        cert["signed_ring"] = record_signed_word(received, raw_word)
        policies = {tuple(v-1 for v in s): bit for s, bit in corners.items()}
        scored = physical(scopes(received), [policies]*2, 16, 896, 3, target=min(wrong)-1)
        assert scored[-1] == [(4560, 24), (6000, 24)]
    return (side, len(parent), len(received), mode, q, paid, d_no, scored), cert


def thresholds():
    out = []
    safety = Fraction(32, 1 << 25)
    for profile, repetition in [((7199, 0, 1), 120000), ((9599, 0, 1), 160000)]:
        bounds = tuple_price_enclosure(profile, repetition, 55)
        assert bounds[0]-safety > Fraction(93852, 10**6) > Fraction(3, 32)
        out.append((repetition, float(bounds[0]-safety)))
    return out


if __name__ == "__main__":
    print("Incompatible root covers and exact native prices", conflict_covers(), thresholds(), flush=True)
    print("Every native/split lower control and exact orientation losses", [direct_cycle_controls(l) for l in (4, 6)], flush=True)
    for side in (3, 4, 8):
        stats, words = signed_print(side, named=side == 3)
        print("Both signs and two shore choices on the true signed SAT ring", stats, flush=True)
        if words:
            stored = json.loads(Path(__file__).with_name("many_horn_root_native_words.json").read_text())
            assert words == stored
            print("Three named scores", [(k, v["unsatisfied"], v["clauses"]) for k, v in words.items()])
