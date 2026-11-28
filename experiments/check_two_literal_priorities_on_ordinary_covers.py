"""Implication graphs and exact order statistics on the registered signed ordinary covers."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_paired_winding_at_native_junctions import minimum_word
from ordinary_clause_covers_at_five_row_junctions import opposite_port_word, ordinary_cover
from two_literal_priorities_on_ordinary_covers import (
    degree_biased_order, highest_degree_pairs, independent_pairs, occurrences,
    priority_pairs, selected_pair, verified_word,
)


ORDER = 32
BITS = (0, 1)


def name(kind, j, tag, sheet, k):
    base = 2 * j + tag if kind == "A" else 2 * ORDER + 2 * j + tag
    if kind == "C":
        base = 4 * ORDER + tag
    return 1 + k * base + sheet % k


def row_at(i, alpha, j, beta, gamma, sheet, k):
    names = (name("A", i, alpha, sheet, k),
             name("B", j, beta, sheet + (1 ^ beta ^ gamma), k),
             name("C", 0, gamma, sheet, k))
    signs = beta, gamma, alpha ^ ((i & j).bit_count() % 2)
    return tuple(-v if neg else v for v, neg in zip(names, signs))


def four_sign_rows(k):
    return tuple(row_at(1, 0, j, beta, 0, 0, k) for j, beta in product(BITS, repeat=2))


def finite_deletions():
    rows = four_sign_rows(4)
    names = sorted(occurrences(rows))
    assert len(names) == 6
    independent = ordered = 0
    for choices in product(range(3), repeat=4):
        pairs = tuple(selected_pair(row, abs(row[c])) for row, c in zip(rows, choices))
        independent += verified_word(rows, pairs) is None
    for order in permutations(names):
        ordered += verified_word(rows, priority_pairs(rows, order)) is None
    assert independent == 1 and ordered == 48
    return 81, independent, 720, ordered


def priority_moment(m):
    # CDF of the later second order statistic at x=1-y, for two disjoint 16-name lists.
    coefficients = {0: 1, 15: -32, 16: 30, 30: 256, 31: -480, 32: 225}
    return sum(F(m * a, m + j) for j, a in coefficients.items())


def window_probability(a_count):
    return sum((-1) ** (j + 1) * comb(a_count, j) * priority_moment(j + 1)
               for j in range(1, a_count + 1))


def interleaving_probability(a_count):
    # Condition on the rank of the later second arrival in the merged red/blue order.
    previous = total = F(0)
    for rank in range(1, 33):
        choices = sum(comb(16, red) * comb(16, rank - red)
                      for red in range(max(2, rank - 16), min(16, rank - 2) + 1))
        cdf = F(choices, comb(32, rank))
        rising = F(prod(range(rank, rank + a_count)), prod(range(33, 34 + a_count)))
        conditional = F(33 - rank, 33) - (33 - rank) * rising
        total += (cdf - previous) * conditional
        previous = cdf
    assert previous == 1
    return total


def rational_bounds():
    diffs = Counter()
    for left, right in product(combinations(range(16), 2), repeat=2):
        d, e = left[0] ^ left[1], right[0] ^ right[1]
        eligible = sum(((i & d).bit_count() % 2) * ((i & e).bit_count() % 2) for i in range(16))
        assert eligible == (8 if d == e else 4)
        diffs[2 * eligible] += 1
    assert diffs == {8: 13440, 16: 960}
    for m in (8, 16):
        assert window_probability(m) == interleaving_probability(m)
    p = sum(count * window_probability(m) for m, count in diffs.items()) / sum(diffs.values())
    assert p == F(81440832160314339359, 96845140757687397075)
    assert (1 - p) ** 20 < F(1, 1 << 53)
    assert (4 * p * (1 - p)) ** 10 < F(1, 1 << 9)
    assert F(3, 2) ** 4096 > 1 << (2266 + 130)
    assert F(6, 5) ** (4096 * 5) > 1 << (4096 + 5 * (130 + 128))
    assert F(1, 65) ** 2 * F(64, 65) ** 128 > F(1, 1 << 15)
    for rate in (F(1), F(3, 2), F(8), F(100), F(100000)):
        exact = prod(j * rate / (9 + j * rate) for j in range(1, 7)) / (10 + 6 * rate)
        assert exact >= 1 / (80080 * rate)
    return sum(diffs.values()), p


def priority_windows(k, rank, originals):
    seen, hits = set(), 0
    for r, gamma in product(range(k), BITS):
        variables = {name("C", 0, gamma, r, k)}
        smallest = []
        for beta in BITS:
            sheet = r + (1 ^ beta ^ gamma)
            options = [(rank[name("B", j, beta, sheet, k)], j) for j in range(16 * gamma, 16 * gamma + 16)]
            variables.update(name("B", j, beta, sheet, k) for _, j in options)
            smallest.append(sorted(options)[:2])
        diffs = [l[0][1] ^ l[1][1] for l in smallest]
        candidates = []
        for i, alpha in product(range(16 * gamma, 16 * gamma + 16), BITS):
            v = name("A", i, alpha, r, k)
            variables.add(v)
            if all((i & difference).bit_count() % 2 for difference in diffs):
                candidates.append((rank[v], i, alpha))
        assert len(candidates) in (8, 16)
        assert len(variables) == 65 and not seen & variables
        seen.update(variables)
        a_rank, i, alpha = max(candidates)
        threshold = max(l[-1][0] for l in smallest)
        if min(a_rank, rank[name("C", 0, gamma, r, k)]) > threshold:
            rows = tuple(row_at(i, alpha, j, beta, gamma, r, k)
                         for beta in BITS for _, j in smallest[beta])
            assert all(row in originals for row in rows)
            selected = tuple(selected_pair(row, min(map(abs, row), key=rank.__getitem__)) for row in rows)
            assert {(a < 0, c < 0) for a, c in selected} == set(product(BITS, repeat=2))
            assert verified_word(rows, selected) is None
            hits += 1
    assert seen == set(rank)
    return hits


def rare_core(k, r):
    """Build the actual signed three-sheet implication core in the rate comparison."""
    rows = {}
    for u, beta in product((r - 1, r), BITS):
        for sheet, gamma in ((u, beta), (u + 1, 1 - beta)):
            row = row_at(0, 0, 0, beta, gamma, sheet, k)
            rows[row] = abs(row[2])
    for beta, j in product(BITS, repeat=2):
        row = row_at(1, 0, j, beta, 0, r, k)
        rows[row] = abs(row[0])
        neighbor = r + (1 if beta == 0 else -1)
        row = row_at(0, 0, j, beta, 1, neighbor, k)
        rows[row] = abs(row[2])
    return rows


def three_sheet_controls(rng):
    counts = orders = 0
    for k in (4, 6, 10):
        originals = set(ordinary_cover(ORDER, k, True))
        seen = set()
        for r in range(1, k - 1, 3):
            certified = rare_core(k, r)
            assert certified.keys() <= originals
            names = set(occurrences(certified))
            c_names = [v for v in names if v > 4 * ORDER * k]
            first = name("A", 1, 0, r, k)
            slow = list(names - set(c_names) - {first})
            assert len(slow) == 9 and len(c_names) == 6 and not names & seen
            seen.update(names)
            pairs = tuple(selected_pair(row, removed) for row, removed in certified.items())
            assert verified_word(tuple(certified), pairs) is None
            for _ in range(20):
                rng.shuffle(c_names)
                rng.shuffle(slow)
                assert pairs == priority_pairs(tuple(certified), [first] + c_names + slow)
                orders += 1
            counts += len(certified)
    return counts, orders


def scramble(rows, rng):
    names = sorted(occurrences(rows))
    labels = rng.sample(range(7, 4 * len(names) + 7), len(names))
    map_to = {v: lab * rng.choice((-1, 1)) for v, lab in zip(names, labels)}
    printed = [tuple(rng.sample([map_to[abs(v)] * (1 if v > 0 else -1) for v in row], 3)) for row in rows]
    rng.shuffle(printed)
    return tuple(printed)


def full_covers(rng):
    scopes = windows = finite_hits = scc = native = masks = 0
    for k in (2, 4, 6):
        yes = tuple(ordinary_cover(ORDER, k, True))
        originals = set(yes)
        counts = occurrences(yes)
        signs = Counter(v for row in yes for v in row)
        assert len(counts) == 130 * k and len(originals) == len(yes) == 8192 * k
        assert all(signs[v] == signs[-v] for v in counts)
        assert Counter(counts.values()) == {128: 128 * k, 4096: 2 * k}
        planted = {v: ((v - 1) % k) % 2 for v in counts}
        truth = Counter(sum(planted[abs(v)] ^ (v < 0) for v in row) for row in yes)
        assert truth == {1: len(yes) // 2, 2: len(yes) // 2}
        assert direct_loss(yes, opposite_port_word(yes)) == 0
        scopes += len(yes)
        for trial in range(8):
            order = degree_biased_order(yes, 1, rng)
            hits = priority_windows(k, {v: j for j, v in enumerate(order)}, originals)
            finite_hits += hits
            windows += 2 * k
            if trial < 2:
                word = verified_word(yes, priority_pairs(yes, order))
                assert not hits or word is None
                scc += 1
        assert verified_word(yes, independent_pairs(yes, rng)) is None
        scc += 1
        for planted_input in BITS:
            rows = scramble(yes if planted_input else ordinary_cover(ORDER, k, False), rng)
            pairs = highest_degree_pairs(rows)
            word = verified_word(rows, pairs)
            assert (word is not None) == bool(planted_input)
            if word is not None:
                assert direct_loss(rows, word) == 0
                if k == 2:
                    for dec in BITS:
                        native += minimum_word(rows, word, dec)
            scc += 1
        order = degree_biased_order(yes, 1 << 40, rng)
        assert verified_word(yes, priority_pairs(yes, order)) is not None
        scc += 1
        # Conditional on C, each active row sees two independent fair ordinary bits.
        for test in range(16):
            values = {name("C", 0, gamma, r, k): (test >> (2 * r + gamma)) & 1
                      if k == 2 else rng.randrange(2) for gamma, r in product(BITS, range(k))}
            active = Counter()
            for a, b, c in yes:
                if values[abs(c)] == (c < 0):
                    active[abs(a)] += 1
                    active[abs(b)] += 1
            assert sum(active.values()) == len(yes)
            assert sum(u * u for u in active.values()) <= 532480 * k
            masks += 1
    return scopes, windows, finite_hits, scc, native, masks


if __name__ == "__main__":
    rng = Random(24601)
    print("exhaustive independent deletions and uniform orders with failed SCCs", finite_deletions(), flush=True)
    print("exact Walsh pairs and independent order-statistic probability", rational_bounds(), flush=True)
    print("three-sheet source rows and clock orders", three_sheet_controls(rng), flush=True)
    print("ordinary rows, disjoint windows, failures, SCCs, native rows, conditioned sensitivities", full_covers(rng))
