"""Check all three selected strata, the compiled inverter and the strict dyadic transition."""

from functools import lru_cache
from math import comb
from random import Random

from check_named_clique_witnesses_on_ordinary_edge_permissions import read
from check_shared_negations_on_matching_products import negations, pack
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from hamming_weight_census_on_distinct_signed_sat_rows import saturated_rows
from optimal_positive_address_cuts_on_dense_sat_lists import literal_leq, one_bit_comparison, site_radius
from sat_witness_inversions_on_permissions_and_binary_addresses import write_fields
from three_positive_strata_on_dense_signed_sat_lists import (
    bin_sizes, bitwise_sort, compile_strata, rank_wires,
)


def all_signatures():
    signatures = comparisons = 0
    for height in range(3):
        width = 2 * height + 1
        circuit = Circuit(width)
        _, outputs = rank_wires(circuit, tuple(range(height)), tuple(range(height, width)))
        assert not negations(circuit)
        numbers = []
        for raw in range(1 << width):
            flags = [(raw >> k) & 1 for k in range(width)]
            q = next(j for j, bit in enumerate([*flags[:height], 0]) if not bit)
            value = q + flags[height + q]
            values = circuit.evaluate(flags, 1)
            assert [values[k] for k in outputs] == [value >= j for j in range(1, height + 2)]
            numbers.append(value)
            signatures += 1
        for a, va in enumerate(numbers):
            for b, vb in enumerate(numbers):
                if a & b == a:
                    assert va <= vb
                    comparisons += 1
    rng = Random(1667)
    for length in range(1, 70):
        rows = [rng.randrange(1 << 13) for _ in range(length)]
        sorted_columns = bitwise_sort(rows)
        for bit in range(13):
            expected = sum((r >> bit) & 1 for r in rows)
            assert [bool(r >> bit & 1) for r in sorted_columns] == [i < expected for i in range(len(sorted_columns))]
    return signatures, comparisons


@lru_cache
def truth_columns(n):
    count = 1 << n
    one = (1 << count) - 1
    positive = [one // ((1 << (1 << j)) + 1) << (1 << j) for j in range(n)]
    return one, positive


@lru_cache(maxsize=32768)
def truth_clause(n, row):
    one, positive = truth_columns(n)
    val = 0
    for v in row:
        a = positive[abs(v) - 1]
        val |= a if v > 0 else a ^ one
    return val


def unique_word(n, rows):
    live, _ = truth_columns(n)
    for row in rows:
        live &= truth_clause(n, tuple(sorted(row, key=abs)))
    assert live.bit_count() == 1
    return live.bit_length() - 1


def flattened_seven():
    rng = Random(424691)
    plan = compile_strata(7, 14)
    flat, outputs = plan.flatten()
    assert len(negations(flat)) == len(negations(plan.final)) == 4
    assert not negations(plan.row)
    cases = []
    for w in range(128):
        rows = rng.sample(saturated_rows(7, w), plan.rows)
        rows = [tuple(rng.sample(row, 3)) for row in rows]
        assert unique_word(7, rows) == w
        if w % 16 == 0:
            assert plan.evaluate(rows)[0] == w
        cases.append(write_fields(rows, 3))
    values = flat.evaluate(pack(cases, flat.inputs), (1 << len(cases)) - 1)
    assert [read(values, outputs, k) for k in range(128)] == list(range(128))
    return len(flat.gates), len(cases)


def hostile_rows(n, r, w, first, second, rng):
    site = 3
    upper = {k for k in range(1, n + 1) if k != site and k & site == site}
    bins = bin_sizes(n, len(upper))
    q = 0 if first >= sum(bins[1:]) else 1 if second >= bins[2] else 2
    buckets = [[] for _ in range(4)]
    catalogue = rng.sample(saturated_rows(n, w), 7 * comb(n, 3))
    for row in catalogue:
        upper_slots = sum(abs(lit) in upper for lit in row)
        flag = upper_slots > q or (upper_slots == q and -site in row)
        buckets[upper_slots].append((flag, row))
    omitted = set()
    for bucket, amount in zip(buckets, (r-first, first-second, second, 0)):
        bucket.sort(key=lambda entry: entry[0] == bool(w >> (site - 1) & 1))
        assert len(bucket) >= amount >= 0
        omitted.update(row for _, row in bucket[:amount])
    actual = [tuple(rng.sample(row, 3)) for row in catalogue if row not in omitted]
    assert len(actual) + r == len(catalogue)
    return actual, q


def final_fifteen():
    rng = Random(526041)
    n = 15
    hits = evaluations = row_scores = 0
    branches = set()
    for r in range(91):
        rules = compile_strata(n, r)
        expected_rails = 15 if r < 69 else 27 if r < 78 else 31
        assert rules.rails == expected_rails
        assert not negations(rules.row) and len(negations(rules.final)) == expected_rails.bit_length()
        if r < 69:
            continue
        t, z = rules.sites[2]
        assert len(t) == 2 and len(z) == 3
        for first, second in ((36, 3), (35, 3), (35, 2), (36, 2)):
            for bit in (0, 1):
                w = (rng.randrange(32768) & ~4) | (bit << 2)
                rows, q = hostile_rows(n, r, w, first, second, rng)
                word, counts = rules.evaluate(rows)
                assert unique_word(n, rows) == word == w
                assert [counts[k] for k in t] == [first < 36, second < 3]
                assert counts[z[q]] == 1 - bit
                if first == 36 and second == 2:
                    assert counts[z[2]] == counts[z[0]]
                # Independent literal count, including every always-accepted row.
                upper = {7, 11, 15}
                score = 0
                for row in rows:
                    k = sum(abs(v) in upper for v in row)
                    score += k > q or (k == q and -3 in row)
                cut = rules.counts[z[q]][1]
                hits += score == cut - bit
                branches.add((tuple(counts[k] for k in t), q))
                evaluations += 1
                row_scores += len(rows)
        left, right = one_bit_comparison(n, 3, r)
        for reference, rows in (left, right):
            assert unique_word(n, rows) == rules.evaluate(rows)[0] == reference
            evaluations += 1
            row_scores += len(rows)
        assert all(all(literal_leq(a, b) for a, b in zip(x, y)) for x, y in zip(left[1], right[1]))
    assert len(branches) == 4 and hits
    return evaluations, row_scores, hits, sorted(branches)


def radius_class(p, weight):
    n = (1 << p) - 1
    l, u = (1 << weight) - 2, (1 << (p - weight)) - 1
    return comb(n-1-min(l,u), 2) + max(0, l*u - comb(max(l,u), 2))


def growing_bands():
    values = []
    for a in range(2, 41):
        p, h = 2*a, 1 << a
        n = h*h - 1
        lowest = radius_class(p, a)
        upper = min(radius_class(p, k) for k in range(1, p + 1) if k != a)
        assert upper - lowest == (h-2)*(h-1)**2//2 + comb(h//2-1, 2)
        rails = n + 2 * comb(p, a)
        assert n.bit_length() == p and rails.bit_length() == (n + 1).bit_length() == p + 1
        if a <= 4:
            assert [(s, site_radius(n, s)[1]) for s in range(1, n + 1)
                    if site_radius(n, s)[1] < upper] == [(s, lowest) for s in range(1, n + 1)
                                                         if s.bit_count() == a]
        values.append((p, n, lowest, upper, rails))
    return len(values), values[:3]


if __name__ == "__main__":
    print("complete local signatures and positive comparisons", *all_signatures(), flush=True)
    print("flattened original gates and literal words", *flattened_seven(), flush=True)
    print("dyadic families and first three exact-price bands", *growing_bands(), flush=True)
    print("all last fifteen-name radii, whole inputs, clause scores, unit margins, strata",
          *final_fifteen(), flush=True)
