"""Compare fixed and reoptimized physical pivots on one signed 128-pivot packet."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb

from check_matched_last_words_on_two_scope_socket_prints import (
    BASE, clauses_on_cover, inverse_old_words, matched_native_packet,
)
from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from recovering_original_clauses_from_repeated_query_evaluations import recover_original
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word, lift_literal_word
from three_nearest_evaluations_on_numbered_sat_banks import (
    minimum_charge_center, nearest_numbered_word, three_nearest_labels,
)


def recovered_repairs(rules, inverse):
    n, relations, union, interpretation, tables = repeated_tables(rules)
    original = recover_original(relations, union)
    center = minimum_charge_center(original.clauses)
    choices = three_nearest_labels(original, relations, center)
    old = inverse[2]
    for bank, lit in original.bank_literals.items():
        v, flip = interpretation[bank]
        assert center[abs(lit)] ^ (lit < 0) ^ flip == old[v]
    repair_tables = [{} for _ in range(3)]
    pattern = Counter()
    for selected, (components, meanings) in zip(choices, tables, strict=True):
        scopes = tuple(scope for scope, _ in components)
        for labels, key in zip(repair_tables, selected, strict=True):
            values = meanings[key]
            labels[scopes] = values
            for j, ((scope, holes), value) in enumerate(zip(components, values, strict=True)):
                origin = sum(old[n*j+v] << k for k, v in enumerate(scope))
                assert value not in holes and (origin ^ value).bit_count() == (origin in holes)
        pattern[len(set(selected))] += 1
    return repair_tables, dict(pattern)


def printed_comparison(rules, inverse, repairs):
    packet = matched_native_packet(rules, inverse)
    matched, center, parent = inverse[1:]
    singles = [packet.read(labels) for labels in repairs]
    majority = {v: int(sum(x[v] for x in singles) >= 2) for v in singles[0]}
    words = singles + [majority, packet.read({s: p[1] for s, p in parent.items()}),
                       packet.read({s: p[0] for s, p in parent.items()})]
    reports = []
    for decorated in (False, True):
        printed = [tuple(reversed(c)) for block in print_native(packet.rows, decorated)[2] for c in block]
        packet.shuffle_rng.shuffle(printed)
        source, mode = record_from_native(printed)
        assert mode == decorated and source.rows == packet.rows
        _, quotient = next(full_block_quotients(source, [packet.copies]))
        stars = {star.pivot: source.rows[30*j:30*j+30] for j, star in enumerate(source.stars)}
        ids = {abs(lit): abs(lit) for row in printed for lit in row}
        results = []
        for j, bits in enumerate(words):
            framed = {}
            for v, bit in bits.items():
                label, flip = quotient.coordinates[v]
                assert framed.setdefault(label, bit ^ flip) == bit ^ flip
            fixed = (matched if j == len(words)-1 else center)[packet.common_site]
            scores = []
            for orientation in (0, 1):
                exterior = {v: framed[quotient.coordinates[v][0]] ^ quotient.coordinates[v][1] ^ orientation
                            for v in bits}
                raw = exterior | dict.fromkeys(stars, fixed)
                paid = literal_score(source.rows, raw)
                pinned = lift_literal_word(printed, source.rows, mode, ids, raw, paid)
                best = complete_literal_word(printed, source.rows, mode, ids, stars, exterior)
                for full, cost in (pinned, best):
                    assert full.keys() == ids.keys() and literal_score(printed, full) == cost
                assert best[1] <= pinned[1]
                scores.append((pinned[1], best[1]))
            results.append(tuple(scores))
        reference = (960, 960, 0, 960, 960, 0)
        assert all(pair == ((cost, cost), (cost, cost)) for pair, cost in zip(results, reference, strict=True))
        pairs = [(a, b) for _, a, b in source.rows]
        assert not parity_error(pairs, forest_word(pairs))
        _, constant = complete_literal_word(printed, source.rows, mode, ids, stars, dict.fromkeys(words[0], 0))
        assert constant > 0
        blind, blind_cost = nearest_numbered_word(printed)
        assert literal_score(printed, blind) == blind_cost == 0
        reports.append((len(printed), len(stars), results, blind_cost))
    assert reports[0][2:] == reports[1][2:]
    return reports


def optimized_mean(p, q):
    def tails(rate):
        masses = [comb(15, j) * rate**j * (1-rate)**(15-j) for j in range(16)]
        return [sum(masses[j:]) for j in range(1, 16)]

    return sum(a*b for a, b in zip(tails(p), tails(q), strict=True))


def spectral_replay():
    """Independent mask/noise sum for every self-dual Boolean function of three bits."""
    cases = 0
    for first in range(16):
        values = [1 - 2*((first >> i) & 1) for i in range(4)]
        values += [-v for v in reversed(values)]
        spectrum = {s: F(sum(v*(-1)**((s & i).bit_count()) for i, v in enumerate(values)), 8)**2
                    for s in range(8)}
        assert sum(spectrum.values()) == 1 and all(s.bit_count() % 2 or not w for s, w in spectrum.items())
        for forced, rate in product(range(8), (F(0), F(1, 32), F(1, 3))):
            optional = 7 ^ forced
            direct = F(0)
            for noise in range(8):
                if noise & forced:
                    continue
                flips = noise.bit_count()
                weight = rate**flips * (1-rate)**(optional.bit_count()-flips)
                direct += weight * F(sum(values[i] == values[i ^ noise ^ forced] == 1 for i in range(8)), 8)
            corr = sum(w * (-1)**((s & forced).bit_count()) * (1-2*rate)**((s & optional).bit_count())
                       for s, w in spectrum.items())
            assert direct == (1+corr)/4
            cases += 1
    return cases


def projected_odd_sets(rules, center):
    """Sample every odd subset of all common nearest labels, including three distinct labels."""
    arms = defaultdict(list)
    n = 1 + max(v for scope, _ in rules for v in scope)
    nearest = {}
    for j in range(2):
        for scope, holes in rules:
            origin = sum(center[n*j+v] << i for i, v in enumerate(scope))
            nearest[j, scope] = [t for t in range(8) if t not in holes and
                                 (t ^ origin).bit_count() == (origin in holes)]
    for scope, holes in rules:
        for pos, v in enumerate(scope):
            arms[v].extend([(scope, pos)] * len(holes))
    total = F(0)
    masks_seen = Counter()
    for u, v in product(arms, repeat=2):
        hist = Counter()
        for (a, i), (b, j) in product(arms[u], arms[v]):
            labels = list(product(nearest[0, a], nearest[1, b]))
            for mask in range(1, 1 << len(labels)):
                if mask.bit_count() % 2 == 0:
                    continue
                projected = 0
                for k, (x, y) in enumerate(labels):
                    if mask >> k & 1:
                        point = ((x >> i) & 1) + 2*((y >> j) & 1)
                        projected ^= 1 << point
                assert projected.bit_count() % 2 == 1
                hist[projected] += F(1, 25 * 2**(len(labels)-1))
                masks_seen[mask.bit_count()] += 1
        assert sum(hist.values()) == 1
        collision = sum(p*p for p in hist.values())
        square = sum(sum(p * (-1)**((key & f).bit_count()) for key, p in hist.items())**2
                     for f in range(16))/16
        assert collision == square
        total += collision
    average = total / len(arms)**2
    assert masks_seen[3] and average <= F(74, 75)**2
    return len(arms)**2, dict(masks_seen), average


def numerical_bounds():
    mu = optimized_mean(F(1, 4), F(1, 4))
    contrast = optimized_mean(F(3, 16), F(5, 16))
    precision = F(1, 2**40)
    h = 3*precision + 5*precision/(1-precision)
    def lower(influence):
        return (1-precision)*(mu - F(15, 2)*(F(74, 75)**1000 + F(2*influence, 2**25)) - 915*h)
    assert contrast < F(45,16) < lower(8000) and lower(3) > F(28171, 10000)
    far_mass = (mu - F(75, 2*2**25) - 915*h - F(45,16)/(1-precision))/30
    assert far_mass > F(1, 6500)
    return tuple(map(float, (mu, contrast, lower(3), lower(8000), far_mass)))


def projected_function_replay():
    """Round arbitrary self-dual four-bit functions using only the permitted coordinates."""
    checked = 0
    for first in range(256):
        g = [1 - 2*((first >> i) & 1) for i in range(8)]
        g += [-v for v in reversed(g)]
        spectrum = [F(sum(v*(-1)**((k & i).bit_count()) for i, v in enumerate(g)), 16)**2
                    for k in range(16)]
        for allowed in range(1, 16):
            mass = sum(weight for k, weight in enumerate(spectrum) if k & ~allowed)
            sums = Counter()
            for i, value in enumerate(g):
                sums[i & allowed] += value
            near = []
            for i in range(16):
                total = sums[i & allowed]
                near.append((1 if total > 0 else -1) if total else
                            (1 if (i & allowed) < ((15 ^ i) & allowed) else -1))
            assert all(v == -near[15 ^ i] for i, v in enumerate(near))
            assert F(sum(a != b for a, b in zip(near, g, strict=True)), 16) <= mass/2
            checked += 1
    return checked


if __name__ == "__main__":
    rules = clauses_on_cover(BASE)
    inverse = inverse_old_words(rules)
    repairs, pattern = recovered_repairs(rules, inverse)
    print("Distinct repaired labels per recovered question", pattern)
    print("Bare and decorated fixed and optimized losses", printed_comparison(rules, inverse, repairs))
    print("Literal independent noise/Fourier identities", spectral_replay())
    print("Squared projected-spectrum bias", projected_odd_sets(rules, inverse[2]))
    print("Fair/biased minima, three-bit and influence-8000 costs, remote spectral mass", numerical_bounds())
    print("Local conditional-majority projections", projected_function_replay())
