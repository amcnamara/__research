"""Independent comparison matchings, compiled raw gates, and complete unique-witness chains."""

from itertools import combinations
from math import comb
from random import Random

from check_named_clique_witnesses_on_ordinary_edge_permissions import read
from check_shared_negations_on_matching_products import negations, pack
from hamming_weight_census_on_distinct_signed_sat_rows import incident_threshold, saturated_rows
from optimal_positive_address_cuts_on_dense_sat_lists import (
    address_classes, common_upper_circuit, context_moves, literal_leq, one_bit_comparison, optimal_address_cut,
    positive_cut_circuit, row_flag, site_radius, stitched_witness_chain,
)
from sat_witness_inversions_on_permissions_and_binary_addresses import row_holds, write_fields


def direct_matchings():
    tests = strict = 0
    for n in range(3, 13):
        for site in range(1, n + 1):
            radius = site_radius(n, site)[1]
            cut = optimal_address_cut(n, site)
            assert cut.deficit == radius
            left, right = cut.comparable_lists()
            assert all(all(literal_leq(a, b) for a, b in zip(s, t)) for s, t in zip(left, right))
            assert sum(cut.flags(r) for r in saturated_rows(n, cut.lower_word)) == cut.threshold + radius - 1
            assert sum(cut.flags(r) for r in saturated_rows(n, cut.upper_word)) == cut.threshold - 1
            strict += radius > incident_threshold(n, site)[2]
            tests += 1
    for n, best in ((7, 11), (8, 16), (11, 31), (15, 69), (19, 122), (23, 190), (31, 354)):
        assert min(site_radius(n, site)[1] for site in range(1, n + 1)) == best
    return tests, strict


def local_rules():
    patterns = set()
    tested = 0
    for n in (7, 11, 15, 19, 23):
        for site in range(1, n + 1):
            kind, d = site_radius(n, site)
            patterns.add(kind)
            scopes = list(combinations(range(1, n + 1), 3))
            incident = [s for s in scopes if site in s]
            assert sum(row_flag(tuple(-v if v == site else v for v in s), site, kind)
                       - row_flag(s, site, kind) for s in incident) == d
            graph = context_moves(*address_classes(n, site))
            assert len(graph) == comb(n - 1, 2) - d
            assert len({frozenset((a, k)) for a, b, k in graph}) == len(graph)
            assert len({frozenset((b, k)) for a, b, k in graph}) == len(graph)
            tested += len(scopes)
    assert patterns == {"all", "any", "three", "four"}
    return tested


def compiled():
    n, r = 7, 10
    circuit, zeros, outputs = positive_cut_circuit(n, r)
    assert len(negations(circuit)) == 3
    assert all(table in (0, 1, 8, 14) for table, parents in circuit.gates)
    rng = Random(59137)
    cases = []
    for word in range(1 << n):
        rows = saturated_rows(n, word)
        for site in (3, 5, 6):
            kind, d = site_radius(n, site)
            marked = [row for row in rows if row_flag(row, site, kind)]
            always = sum(row_flag(s, site, kind) for s in combinations(range(1, n + 1), 3))
            assert len(marked) == 7 * always + (4 - (word >> (site - 1) & 1)) * d
            marked_set = set(marked)
            pool = marked if not word >> (site - 1) & 1 else [row for row in rows if row not in marked_set]
            delete = set(rng.sample(pool, r))
            actual = [tuple(rng.sample(row, 3)) for row in rows if row not in delete]
            rng.shuffle(actual)
            assert len(actual) == 235 and all(row_holds(row, word) for row in actual)
            cases.append((write_fields(actual, n.bit_length()), word))
    values = circuit.evaluate(pack([raw for raw, word in cases], circuit.inputs), (1 << len(cases)) - 1)
    for j, (_, word) in enumerate(cases):
        assert read(values, zeros, j) == ((1 << n) - 1) ^ word
        assert read(values, outputs, j) == word
    return len(cases), len(circuit.gates), sum(235 for _ in cases)


def switched_circuit():
    n, rng = 7, Random(21973)
    total = 0
    gate_counts = []
    for r in range(11, 15):
        circuit, zeros, outputs = common_upper_circuit(n, r)
        assert len(negations(circuit)) == 4
        cases = []
        for word in range(1 << n):
            catalogue = saturated_rows(n, word)
            for omitted_top in (0, 4, 5, r):
                # Give deletions a hostile preference at one vulnerable site.
                site = (3, 5, 6)[word % 3]
                bins = [[], []]
                order = rng.sample(catalogue, len(catalogue))
                for row in order:
                    bins[int(7 in row or -7 in row)].append(row)
                for group in bins:
                    group.sort(key=lambda row: (-site in row) == bool(word >> (site-1) & 1))
                drop = set(bins[1][:omitted_top] + bins[0][:r-omitted_top])
                rows = [tuple(rng.sample(row, 3)) for row in order if row not in drop]
                assert len(rows) == 245 - r and all(row_holds(row, word) for row in rows)
                cases.append((write_fields(rows, 3), word))
        for j in range(0, len(cases), 128):
            block = cases[j:j+128]
            values = circuit.evaluate(pack([raw for raw, w in block], circuit.inputs), (1 << len(block))-1)
            for k, (raw, w) in enumerate(block):
                assert read(values, outputs, k) == w
                assert read(values, zeros, k) == (127 ^ w)
        total += len(cases)
        gate_counts.append(len(circuit.gates))
    return total, gate_counts


def comparisons_and_chains():
    states = rows_tested = comparisons = 0
    for n, site in ((7, 3), (7, 5), (7, 6), (8, 3), (11, 3), (15, 3), (23, 3), (31, 7)):
        d = site_radius(n, site)[1]
        (x, left), (y, right) = one_bit_comparison(n, site)
        assert x ^ y == 1 << (site - 1)
        for word, rows in ((x, left), (y, right)):
            assert len({tuple(sorted(r, key=abs)) for r in rows}) == 7 * comb(n, 3) - d
            assert all(row_holds(row, word) for row in rows)
            positives = sum(1 << k for k in range(n)
                            if sum(-k - 1 in row for row in rows) <= 3 * comb(n - 1, 2))
            assert positives == word
            rows_tested += len(rows)
        assert all(all(literal_leq(a, b) for a, b in zip(ra, rb)) for ra, rb in zip(left, right))
        comparisons += len(left)
        if n == 7:
            for removed in range(d, 15):
                previous_raw = previous_word = None
                decreases = rises = arrivals = 0
                previous_sevens = 0
                for word, rows in stitched_witness_chain(n, site, removed):
                    raw = write_fields(rows, 3)
                    assert [w for w in range(128) if all(row_holds(row, w) for row in rows)] == [word]
                    assert len({frozenset(r) for r in rows}) == len(rows)
                    sevens = sum(7 in row or -7 in row for row in rows)
                    if previous_raw is not None:
                        assert previous_raw != raw and previous_raw & raw == previous_raw
                        decreases += bool(previous_word & ~word)
                        rising = word & ~previous_word
                        if rising:
                            assert rising == 1 << (site - 1)
                            rises += 1
                        assert sevens - previous_sevens >= rising.bit_count() * (15 - removed)
                        arrivals += sevens - previous_sevens
                    previous_raw, previous_word, previous_sevens = raw, word, sevens
                    states += 1
                assert decreases == 8 and rises == 1 and arrivals <= removed
    return states, comparisons, rows_tested


def sorted_seven():
    n, site, x, y = 7, 5, 64, 80
    left = saturated_rows(n, x)
    right = set(saturated_rows(n, y))
    common = [(row, row) for row in left if row in right]
    extras = [((1, 2, -5), (5, 6, -7)), ((1, 4, -5), (1, 5, -7)),
              ((2, 4, -5), (2, 5, -7)), ((3, 4, -5), (3, 5, -7))]
    checked = 0
    for r in range(11, 15):
        a, b = zip(*(common + extras)[:245-r])
        previous = None
        drops = 0
        for word, rows in stitched_witness_chain(n, site, r, ((x, a), (y, b))):
            assert all(tuple(sorted(row, key=abs)) == row for row in rows)
            assert [w for w in range(128) if all(row_holds(row, w) for row in rows)] == [word]
            raw = write_fields(rows, 3)
            if previous:
                source, earlier = previous
                assert source != raw and source & raw == source
                drops += bool(earlier & ~word)
            previous = raw, word
            checked += 1
        assert drops == 8
    assert optimal_address_cut(7, 3, ordered=True).deficit == 14
    return checked


if __name__ == "__main__":
    print("unrestricted address comparison matchings and improvements", *direct_matchings(), flush=True)
    print("enumerated whole-scope tests for all four rules", local_rules(), flush=True)
    print("compiled puncture cases, gates and literal clause scores", *compiled(), flush=True)
    print("switched four-NOT cases and gate counts", *switched_circuit(), flush=True)
    print("exhaustively unique chain states, compared and scored clauses", *comparisons_and_chains(), flush=True)
    print("unique chain states with all literal slots internally sorted", sorted_seven(), flush=True)
