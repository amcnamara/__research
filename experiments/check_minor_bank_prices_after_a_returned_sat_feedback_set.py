"""Check exact-supported wing rows, measured loss prices and full original native words."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_one_hidden_clone_class_after_physical_sat_cycles import difference_rank
from check_rank_priced_quartet_fits_on_expanding_sat_packets import check_full
from check_selecting_native_sat_words_with_hidden_replication import print_permuted
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import BASE_ERROR, connect_and_complement
from guarded_wings_on_opposite_signed_folded_sat_charts import guarded_wings
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word, lift_literal_word
from rounding_hit_rows_after_a_numbered_sat_feedback_deletion import (
    expected_minimum, hit_forms, received_quotient_rounding, received_rounded_pair, round_deletion,
)
from signed_group_feedback_sets_on_numbered_sat_banks import (
    balanced_coordinates, complete_balanced_remainder, minimum_balancing_set, opposition_graph,
)


def check_prices(stats):
    for h0, h1 in product(range(16), repeat=2):
        n = h0+h1
        distance = F(sum(comb(n, z)*abs(z-h1) for z in range(n+1)), 1 << n)
        assert expected_minimum(0, h0, 0, h1) == F(n, 4)-distance/2
        for a0, a1 in product(range(3), repeat=2):
            tail = F(0)
            for j in range(1, min(a0+h0, a1+h1)+1):
                counts = [sum(comb(h, i) for i in range(max(0, j-a), h+1))
                          for a, h in ((a0, h0), (a1, h1))]
                tail += F(counts[0]*counts[1], 1 << n)
            assert tail == expected_minimum(a0, h0, a1, h1)
            stats["independent binomial prices"] += 1
    cutoff = F(45, 16)
    for k in range(31):
        maximum = max(expected_minimum(0, a, 0, b) for a, b in product(range(16), repeat=2) if a+b<=k)
        assert maximum == expected_minimum(0, k//2, 0, (k+1)//2)
        assert (maximum < cutoff) == (k<=14)
        assert (maximum/2 < cutoff) == (k<=26)


def check_true_support(fixture, stats):
    assert Counter(abs(v) for r in fixture.old for v in r) == {1: 5, 2: 5, 3: 5}
    assert len(set(fixture.old)) == 5 and all(len(set(map(abs, r))) == 3 for r in fixture.old)
    assert all(any((abs(v) == 1) != (v < 0) for v in r) for r in fixture.old)
    labels = tuple(product(range(8), repeat=4))
    cells = [tuple(i for i, y in enumerate(labels)
                   if all(any(bool(z & (1 << (abs(v)-1))) != (v < 0) for v in clause)
                          for z, clause in zip(y, (moving, *[fixture.old[1]]*3))))
             for moving in fixture.old[:2]]
    lookup = {}
    signs = {}
    frame_gauges = {}
    for start in range(0, len(fixture.records), 60):
        frame = fixture.records[start:start+60]
        j = frame[0][-1]
        assert set(r[1] for r in frame) == set(range(60))
        assert len(set(r[0] for r in frame)) == 60
        assert len(set(r[-1] for r in frame)) == 1
        signed = tuple(-v if s else v for v, _, _, s, _, _ in frame)
        frame_gauges[signed] = frame_gauges[tuple(-v for v in signed)] = j
        for left, right in zip(frame[::2], frame[1::2]):
            side = left[4]
            assert side == right[4]
            domain = sum(1 << v for v in cells[side])
            for v, index, canon, _, _, _ in (left, right):
                assert canon & ~domain == 0 and canon == min(canon, domain ^ canon)
                assert lookup.setdefault((index, canon), v) == v
                assert signs.setdefault(v, (index, canon)) == (index, canon)
            assert left[2] != right[2]
            possible = set()
            for point in cells[side]:
                x = labels[point][0]
                value = int(not (x >> j & 1))
                a, b = ((record[2] >> point & 1) ^ record[3] for record in (left, right))
                assert value != side or a != b
                possible.add(a ^ b)
                stats["literal eligible right positions"] += 1
            assert possible == {0, 1}
    assert len(lookup) == len(signs) == 518
    old_label = labels.index((1, 1, 1, 1))
    honest = {v: canon >> old_label & 1 for v, (_, canon) in signs.items()}
    pivots = {}
    for i in range(0, len(fixture.rows), 30):
        star = fixture.rows[i:i+30]
        signed = tuple(v for _, a, b in star for v in (a, b))
        j = frame_gauges[signed]
        pivot = int(not (1 >> j & 1))
        pivots[abs(star[0][0])] = pivot
        for p, a, b in star:
            assert pivot != (p < 0) or (honest[abs(a)] ^ (a < 0)) != (honest[abs(b)] ^ (b < 0))
            stats["honest active-bank evaluations"] += 1
    return honest, pivots


def default_losses(rows):
    totals = []
    for bit in (0, 1):
        by_pivot = Counter()
        for p, a, b in rows:
            by_pivot[p] += (bit == (a < 0) and bit == (b < 0))
        totals.append(sum(min(n, by_pivot[-p]) for p, n in by_pivot.items() if p > 0))
    return tuple(totals)


def check_literal_defaults(printed, rows, decorated, stats):
    physical = {abs(v): abs(v) for row in printed for v in row}
    sites = {abs(v) for _, a, b in rows for v in (a, b)}
    stars = defaultdict(list)
    for row in rows:
        stars[abs(row[0])].append(row)
    words = []
    for flip in (0, 1):
        word, _ = complete_literal_word(printed, rows, decorated, physical, stars, dict.fromkeys(sites, flip))
        words.append(word)
    check_full(printed, rows, words, default_losses(rows), stats)


def true_packet(copies, stats):
    f = guarded_wings(copies)
    honest, pivots = check_true_support(f, stats)
    graph = opposition_graph((a, b) for _, a, b in f.rows)
    assert minimum_balancing_set(graph, 1) is None
    found = minimum_balancing_set(graph, 2)
    assert found == {5, 8}
    exact = complete_balanced_remainder(f.rows, graph, found)
    assert len(exact.touched_both) == 8*copies and exact.exterior is None
    assert complete_balanced_remainder(f.rows, graph, {1, 8}).exterior is not None
    assert default_losses(f.rows) == (127*copies,)*2
    assert 32*127*copies >= 3*len(f.rows) > 32*copies
    for decorated in (False, True):
        printed = print_permuted(f.rows, decorated, 517)
        result, words = received_rounded_pair(printed, 2)
        assert result.removed == found and result.paired_pivots == 30*copies
        assert result.touch_histogram == {(0, 0):6*copies, (0, 1):16*copies, (1, 1):8*copies}
        assert result.joint_mean == 2*copies and result.pair_bound == copies
        assert result.losses == (copies, copies)
        check_full(printed, f.rows, words, result.losses, stats)
        check_literal_defaults(printed, f.rows, decorated, stats)
        physical = {abs(v): abs(v) for row in printed for v in row}
        honest_words = [lift_literal_word(printed, f.rows, decorated, physical,
                                          pivots | {v: bit ^ flip for v, bit in honest.items()}, 0)[0]
                        for flip in (0, 1)]
        check_full(printed, f.rows, honest_words, (0, 0), stats)
        print("supported", copies, decorated, "default", default_losses(f.rows), "rounded", result.losses,
              "printed", len(printed), flush=True)


def hidden_socket(stats):
    fixture = guarded_wings()
    rows = fixture.rows
    frames = tuple(tuple(v for _, a, b in rows[i:i+30] for v in (a, b)) for i in range(0, len(rows), 30))
    assert connect_and_complement(frames[::2], 2*31**2*BASE_ERROR.denominator, True) == frames
    for degree, copies, rank in ((32, 16, 282), (64, 32, 382)):
        instance = SocketLift(frames, copies, degree, Random(8506), by_sign=True)
        masks = [sum(1 << (v-1) for v in s) for s in instance.labels]
        assert difference_rank(masks, copies) == rank
        assert len(set(instance.labels[0]) & set(instance.labels[1])) >= 2
        raw = tuple(ordinary_rows(tuple(instance.materialize())))
        assert default_losses(raw) == (127*copies,)*2
        graph = opposition_graph((a, b) for _, a, b in raw)
        assert len(graph) == 900 and minimum_balancing_set(graph, 2) is None
        if degree == 32:
            assert len(graph)-rank > 518
            continue
        for decorated in (False, True):
            printed = print_permuted(raw, decorated, 522)
            length, found, words = received_quotient_rounding(printed, 2)
            assert length == 4 and found.removed == {5, 8} and found.losses == (8, 8)
            assert 32*32 < 3*len(raw) <= 32*127*copies
            check_full(printed, raw, words, (32, 32), stats)
            check_literal_defaults(printed, raw, decorated, stats)
            print("hidden socket", len(raw)//30, decorated, length, "rounded", (32, 32),
                  "printed", len(printed), flush=True)


def asymmetric_print(stats):
    frames = []
    for mask in range(64):
        terms = []
        fresh = 13
        for side in range(2):
            for i in range(3*side, 3*side+3):
                v = 7+i
                terms.extend((i+1, -v if mask >> i & 1 else v))
            for _ in range(12):
                terms.extend((fresh, fresh+1))
                fresh += 2
        frames.append((mask, tuple(terms)))
    raw = tuple(ordinary_rows(frames))
    twins = tuple(ordinary_rows([(i, terms) for i, frame in frames
                                for terms in (frame, tuple(-v for v in frame))]))
    for difference in range(64):
        joint = sum(min(((difference ^ mask) & 7).bit_count(), ((difference ^ mask) >> 3).bit_count())
                    for mask in range(64))
        assert joint == 66
        stats["complete-sign family difference patterns"] += 1
    for decorated in (False, True):
        printed = print_permuted(raw, decorated, 328)
        result, words = received_rounded_pair(printed, 6)
        assert result.removed == set(range(7, 13)) and result.touch_histogram == {(3, 3): 64}
        assert result.paired_pivots == 0 and result.joint_mean == result.pair_bound == 66
        assert result.losses == (66, 0) and 66 > 3*64/4
        check_full(printed, raw, words, result.losses, stats)
        paired_print = print_permuted(twins, decorated, 330)
        paired, paired_words = received_rounded_pair(paired_print, 6)
        assert paired.paired_pivots == 128 and paired.joint_mean == 132 and paired.pair_bound == 66
        check_full(paired_print, twins, paired_words, (66, 66), stats)


def repeated_hit_control(stats):
    # The two distinct physical names are both mapped to 1 by an additional contraction.
    # Under independent raw bits the overlap costs 1/4. After identifying the names
    # it costs 1/2 for equal signs and zero for opposite signs.
    for sign in (1, -1):
        raw = (((1, 3),), ((2, sign*4),))
        assert hit_forms(raw, {1, 2}, {3: 0, 4: 0})
        contracted = (raw[0], ((1, sign*4),))
        try:
            hit_forms(contracted, {1}, {3: 0, 4: 0})
        except ValueError as err:
            assert "repeat" in str(err)
        else:
            raise AssertionError("treated a repeated contracted address as a fresh random bit")
        assert F(sum((x == 0) and (x == (sign < 0)) for x in (0, 1)), 2) == (F(1, 2) if sign > 0 else 0)
        stats["rejected repeated-hit contractions"] += 1


def check_rounding(stats):
    rng = Random(914)
    for _ in range(100):
        rows = []
        for j in range(8):
            pivot = 20+j
            sites = rng.sample(range(1, 10), 8)
            for k, (u, v) in enumerate(zip(sites[::2], sites[1::2])):
                rows.append((pivot if k < 2 else -pivot, u, v if rng.randrange(2) else -v))
        graph = opposition_graph((a, b) for _, a, b in rows)
        removed = minimum_balancing_set(graph, 9)
        gauge, _ = balanced_coordinates(graph, graph.keys()-removed)
        for extra in (set(), set(graph)-removed):
            sites = sorted(removed | extra)
            gauge = {v: bit for v, bit in gauge.items() if v not in extra}
            joint = 0
            for bits in product((0, 1), repeat=len(sites)):
                w = gauge | dict(zip(sites, bits))
                defects = defaultdict(lambda: [0, 0])
                for p, a, b in rows:
                    defects[abs(p)][p < 0] += (w[abs(a)] ^ (a < 0)) == (w[abs(b)] ^ (b < 0))
                joint += sum(min(sides) for sides in defects.values())
                stats["direct restricted exterior assignments"] += 1
            cert = round_deletion(rows, graph, sites, price_both=False)
            assert F(joint, 1 << len(sites)) == cert.joint_mean >= sum(cert.losses)


def main():
    stats = Counter()
    check_prices(stats)
    repeated_hit_control(stats)
    check_rounding(stats)
    for copies in (1, 7):
        true_packet(copies, stats)
    asymmetric_print(stats)
    hidden_socket(stats)
    print(dict(stats), flush=True)


if __name__ == "__main__":
    main()
