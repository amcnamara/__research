"""Check the signed-bias obstruction, socket conditioning and two raw solver baselines."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from random import Random

from certifying_balanced_remainders_on_a_numbered_sat_print import verify_numbered_dual
from check_one_hidden_clone_class_after_physical_sat_cycles import socket_input
from check_rank_priced_quartet_fits_on_expanding_sat_packets import check_full
from check_selecting_native_sat_words_with_hidden_replication import print_permuted
from choosing_pivot_polarities_before_exterior_pairs import forest_word
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, balanced_fallback
from fixing_numbered_sat_exteriors_by_the_paired_native_mean import count_shapes, round_exterior
from guarded_wings_on_opposite_signed_folded_sat_charts import guarded_wings
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from rounding_hit_rows_after_a_numbered_sat_feedback_deletion import expected_minimum, round_deletion
from signed_group_feedback_sets_on_numbered_sat_banks import (
    balanced_coordinates, minimum_balancing_set, opposition_graph,
)


def binomial_price(a, b):
    """Sum the two independent tails, without calling the rounding routine."""
    return sum(F(sum(comb(a, i) for i in range(j, a + 1)) *
                 sum(comb(b, i) for i in range(j, b + 1)), 1 << (a + b))
               for j in range(1, min(a, b) + 1))


def price_constants(stats):
    full = binomial_price(15, 15)
    assert full == F(861210285, 134217728)
    for a, b in product(range(16), repeat=2):
        price = binomial_price(a, b)
        assert price == expected_minimum(0, a, 0, b)
        assert price >= full * F(a*b, 225) >= full * (1 - F(30-a-b, 15))
        assert price >= full - F(30-a-b, 2)
        if a < 14:
            assert 2*binomial_price(a+1, b) >= price + binomial_price(a+2, b)
        stats["bank histogram cells"] += 1
    for stars in range(1, 100):
        for empty_bank in range(stars+1):
            rho = F(15*empty_bank, 30*stars)
            assert full*(1-2*rho) == F(stars-empty_bank, stars)*full
            stats["sharp aggregate histogram points"] += 1

    eta = F(1, 2**25)
    primary = (4*eta + 2*eta + 2*eta/(1-eta)
               + 2*(eta/(1-eta) + 2*eta/(1-eta)) + 2*eta) * F(61, 59)
    assert primary < 32*eta < F(1, 10**6)
    assert DEGREE == 3571320 and DEGREE < 2**22
    # L >= (2^16)D, B <= L, G <= 60B.  Thus G log(60P+1)/N
    # is at most D log(64 L^2)/L.  The latter decreases above the minimum.
    log_two_upper = F(694, 1000)
    assert sum(log_two_upper**j / factorial(j) for j in range(6)) > 2
    assert 82*log_two_upper / 2**16 < F(1, 1000)
    deviation = F(1, 1000)
    rate = DEGREE*deviation**2/4 - log_two_upper - F(1, 1000)
    assert rate > F(197, 1000)
    bias = F(1003, 10**6)
    assert primary + F(1, 10**6) + deviation + F(1, 30*2**48) < bias
    assert full*(1-2*bias) > F(64036, 10000) > F(45, 8)
    assert 2*full - 30*bias > F(45, 4)
    needed = (1-F(45, 8)/full)/2
    assert F(616, 10000) < needed < F(617, 10000)
    print("binomial", full, "required kept fraction", needed,
          "conditional rate before the acceptance prefactor", rate, flush=True)


def partial_signs(stats):
    """Compare every ternary restriction to all of its binary extensions."""
    pairs = tuple(combinations(range(4), 2))
    raw_words = tuple(product((-1, 1), repeat=4))
    restrictions = []
    for word in product((-1, 0, 1), repeat=4):
        completions = tuple(i for i, x in enumerate(raw_words)
                            if all(y == 0 or y == z for y, z in zip(word, x)))
        restrictions.append((tuple(word[u]*word[v] for u, v in pairs), completions))
    word_products = tuple(tuple(x[u]*x[v] for u, v in pairs) for x in raw_words)
    for labels in product(range(4), repeat=len(pairs)):
        # Each simple pair can carry neither sign, either sign, or both in parallel.
        signs = tuple((0, -1, 1, 0)[label] for label in labels)
        weights = tuple((0, 1, 1, 2)[label] for label in labels)
        costs = [sum(s*v for s, v in zip(signs, values)) for values in word_products]
        absolute = max(map(abs, costs))
        for values, completions in restrictions:
            partial = sum(s*v for s, v in zip(signs, values))
            internal = sum(w*abs(v) for w, v in zip(weights, values))
            assert partial*len(completions) == sum(costs[i] for i in completions)
            assert abs(partial) <= absolute
            if partial == -internal:
                assert internal <= absolute
                stats["balanced restrictions"] += 1
            stats["signed graph and partial word comparisons"] += 1


def signed_pool_laws(stats):
    """Compare every two-clone signed permutation to independent port draws at their modes."""
    frames = ((1, 2, 3, 4), (-1, -2, -3, -4))
    groups = tuple(v for frame in frames for v in frame)
    laws = [Counter() for _ in range(256)]
    for flips in product((0, 1), repeat=8):
        layout = {v: (bit, 1-bit) for v, bit in zip(groups, flips)}
        lift = SocketLift(frames, 2, 2, placements=layout, by_sign=True)
        signed_pairs = []
        for _, ports in lift.materialize():
            signed_pairs.extend(zip(ports[::2], ports[1::2]))
        for mask in range(256):
            total = sum(1-2*(((mask >> (abs(a)-1)) ^ (mask >> (abs(b)-1))
                              ^ (a < 0) ^ (b < 0)) & 1) for a, b in signed_pairs)
            laws[mask][total] += 1
            stats["signed socket words and layouts"] += 1
    for mask, observed in enumerate(laws):
        ones_by_type = [((mask >> (2*i)) & 3).bit_count() for i in range(4)]
        per_pair = []
        for i in (0, 2):
            a, b = ones_by_type[i:i+2]
            values = Counter()
            for first in product((0, 1), repeat=2):
                if sum(first) != a:
                    continue
                for second in product((0, 1), repeat=2):
                    if sum(second) == b:
                        values[sum(1-2*(x ^ y) for x, y in zip(first, second))] += 1
            per_pair.append(values)
        law = Counter({0: 1})
        for part in per_pair * 2:
            next_law = Counter()
            for value, n in law.items():
                for extra, multiplicity in part.items():
                    next_law[value+extra] += n*multiplicity
            law = next_law
        assert {v: F(n, law.total()) for v, n in law.items()} == {
            v: F(n, observed.total()) for v, n in observed.items()
        }
        means = [1-n for n in ones_by_type]
        predicted = 4*(means[0]*means[1] + means[2]*means[3])
        assert sum(n*v for v, n in observed.items()) == predicted*observed.total()
        stats["complete conditional socket histograms"] += 1


def read_stars(printed):
    source, decorated = record_from_native(printed)
    stars = {star.pivot: source.rows[30*i:30*i+30] for i, star in enumerate(source.stars)}
    physical = {abs(v): abs(v) for row in printed for v in row}
    return source, decorated, stars, physical


def complete_pair(printed, raw, decoded, exterior, stats):
    source, decorated, stars, physical = decoded
    outcomes = [complete_literal_word(printed, source.rows, decorated, physical, stars,
                                      {v: b ^ flip for v, b in exterior.items()})
                for flip in (0, 1)]
    words, costs = zip(*outcomes)
    check_full(printed, raw, words, costs, stats)
    return costs


def partial_profile(rows, values):
    bank_counts = {}
    moment = 0
    for p, a, b in rows:
        term = values[abs(a)] * values[abs(b)] * (-1 if (a < 0) != (b < 0) else 1)
        moment += term
        banks = bank_counts.setdefault(abs(p), [0, 0])
        banks[p < 0] += int(term == 0)
    return moment, Counter(tuple(sorted(banks)) for banks in bank_counts.values())


def divisor_profiles(source, stats):
    lengths = []
    for length, q in full_block_quotients(source, block_lengths(len(source.stars))):
        names = {abs(v) for _, a, b in q.rows for v in (a, b)}
        for salt in range(4):
            y = {v: ((v*v + (salt+1)*v + salt) % 7) % 3 - 1 for v in names}
            raw_y = {v: y[t]*(-1 if phase else 1) for v, (t, phase) in q.coordinates.items()
                     if t in names}
            base, hist = partial_profile(q.rows, y)
            actual, raw_hist = partial_profile(source.rows, raw_y)
            assert actual == length*base
            assert raw_hist == {k: length*w for k, w in hist.items()}
            stats["signed quotient moment and bank profiles"] += 1
        lengths.append(length)
    return tuple(lengths)


def flat_and_fallback(stats):
    # Both signs occur equally often at each of the 30 distinct exterior pairs.
    # For the zero word the nonnegated pivot bank is always fully opposed.
    raw = []
    for shift in (0, 1):
        for conjugate in (1, -1):
            for _ in range(2):
                pivot = 61 + len(raw)//30
                for j in range(30):
                    opposed = int(j < 15) ^ shift
                    a, b = conjugate*(2*j+1), conjugate*(2*j+2)
                    raw.append((pivot if opposed else -pivot, a, -b if opposed else b))
    flat = tuple(raw)
    for name, rows in (("flat", flat), ("fallback", tuple(balanced_fallback(4)))):
        for decorated in (False, True):
            printed = tuple(print_permuted(rows, decorated, 916))
            decoded = read_stars(printed)
            source = decoded[0]
            graph = opposition_graph((a, b) for _, a, b in source.rows)
            result = minimum_balancing_set(graph, 30 if name == "flat" else 0)
            assert result is not None
            assert balanced_coordinates(graph, graph.keys()-result) is not None
            fit = round_deletion(source.rows, graph, result)
            if name == "flat":
                assert len(result) == 30
                assert all(len(adjacent) == 2 and adjacent[0][0] == adjacent[1][0]
                           and adjacent[0][1] != adjacent[1][1] for adjacent in graph.values())
                assert fit.joint_mean == len(source.stars)*binomial_price(15, 15)
                assert set(divisor_profiles(source, stats)) == {1, 2}
                exterior = dict.fromkeys(graph, 0)
            else:
                assert len(result) == fit.joint_mean == 0
                exterior, _ = balanced_coordinates(graph, set(graph))
                score, hist = partial_profile(source.rows, {v: 1-2*b for v, b in exterior.items()})
                assert score == -len(rows) and hist == {(0, 0): len(source.stars)}
            assert complete_pair(printed, rows, decoded, exterior, stats) == (0, 0)
            print(name, "deleted", len(result), "initial J/P", fit.joint_mean/len(source.stars),
                  "actual zero pair", len(printed), flush=True)


def simple_dual_control(stats):
    # A round-robin near-factorization of K61, omitting the last matching.
    raw = []
    for center in range(60):
        for step in range(1, 31):
            sign = 1 if step <= 15 else -1
            a = 1 + (center-step) % 61
            b = 1 + (center+step) % 61
            raw.append((sign*(62+center), sign*a, sign*b))
    raw = tuple(raw)
    names = set(range(1, 62))
    edges = {tuple(sorted((abs(a), abs(b)))) for _, a, b in raw}
    missing = set(combinations(sorted(names), 2)) - edges
    assert len(edges) == len(raw) == 1800
    assert len(missing) == 30 and len({v for pair in missing for v in pair}) == 60
    for decorated in (False, True):
        printed = tuple(print_permuted(raw, decorated, 149))
        diag = dict.fromkeys(names, F(1, len(raw)))
        certificate = verify_numbered_dual(printed, diag)
        assert certificate.kept_fraction_upper == F(61, 1800)
        assert certificate.excludes_initial_passing_certificate
        assert certificate.joint_price_per_pivot_lower > F(45, 8)
        # On the span constant on each omitted pair and summing to zero, the
        # given diagonal exactly kills the negative eigenvalue. Check both sides.
        for factor in (F(999, 1000), F(1001, 1000)):
            try:
                verified = verify_numbered_dual(printed, {v: f*factor for v, f in diag.items()})
            except ValueError as error:
                assert "positive semidefiniteness" in str(error) and factor < 1
            else:
                assert factor > 1 and verified.excludes_initial_passing_certificate
            stats["perturbed rational duals"] += 1
        decoded = read_stars(printed)
        assert complete_pair(printed, raw, decoded, dict.fromkeys(names, 0), stats) == (0, 0)
        print("simple 61-site dual", decorated, certificate, "actual", (0, 0), flush=True)


def no_division_controls(stats):
    rows = guarded_wings().rows
    frames = tuple(tuple(v for _, a, b in rows[i:i+30] for v in (a, b))
                   for i in range(0, len(rows), 30))
    lifted = SocketLift(frames, 32, 64, Random(8506), by_sign=True)
    wings = tuple(ordinary_rows(tuple(lifted.materialize())))
    for rows, seed, expected in ((wings, 522, (374, 353)), (socket_input()[0], 19, (64, 71))):
        for decorated in (False, True):
            printed = tuple(print_permuted(rows, decorated, seed))
            decoded = read_stars(printed)
            source, _, stars, _ = decoded
            sites = {abs(v) for _, a, b in source.rows for v in (a, b)}
            fit = round_exterior(count_shapes(stars, {v: (v, 0) for v in sites}))
            tree = forest_word((a, b) for _, a, b in source.rows)
            assert complete_pair(printed, rows, decoded, fit.word, stats) == expected
            assert complete_pair(printed, rows, decoded, tree, stats) == (0, 0)
            lengths = divisor_profiles(source, stats)
            assert {4, 32} <= set(lengths)
            print("physical", len(stars), decorated, "pair mean", expected, "forest", (0, 0),
                  "numbered clauses", len(printed), "profile divisors", lengths, flush=True)


def main():
    stats = Counter()
    price_constants(stats)
    partial_signs(stats)
    signed_pool_laws(stats)
    flat_and_fallback(stats)
    simple_dual_control(stats)
    no_division_controls(stats)
    print(dict(stats))


if __name__ == "__main__":
    main()
