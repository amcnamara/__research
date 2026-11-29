"""Check the retained-fiber price and adjacent clean temperature on the named SAT test."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_genuine_hot_sat_rows_and_one_cold_temperature import ln
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import affine_subset_draw
from included_rows_at_one_common_sat_temperature import grid_weight
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from shortened_currents_and_sampled_star_equations import near_square_sample
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import binary_system, parity


def entropy_upper(z):
    return z*ln(1/z)[1] + (1-z)*ln(1/(1-z))[1]


def numerical_margins():
    cm, cp = F(1039999, 10**6), F(26, 25)+F(1, 10**11)
    low, mid = F(497, 500), F(49, 50)
    assert 2*cp*mid**58 < 1
    assert (cm-1)*ln(2)[0] > F(1, 40)
    assert 60*cm*low**59 > 43
    assert entropy_upper(F(1, 100)) + cm*ln((1+low**60)/2)[1] + F(1, 2000) < 0
    assert F(10, 27)**40 < F(1, 10**16)
    miss = F(205, 10**10)
    volume = F(26, 25)*(entropy_upper(miss)+miss*ln(2)[1])
    assert volume < F(414, 10**9) < F(1, 2000000)-F(1, 10**16)

    mu, prune = F(62400001, 10**6), F(25, 10**11)
    assert ln(60)[1]+128-mu-128*ln(128/mu)[0] < ln(F(214, 10**12))[0] < ln(prune)[0]
    w = grid_weight(2667)
    s = F(1000018, 10**6)
    t = (1-s*w)/(1+s*w)
    hot = grid_weight(2666)
    assert (1-hot)/(1+hot) < F(94738, 10**5) < t
    gap = cp*ln(1+t)[0]-ln(2)[1]
    assert gap > F(46, 10**9)
    assert 120*cp*t*low**59/(1+t) > 40
    assert entropy_upper(F(1, 100)) + cp*ln((1+t*low**60)/(1+t))[1] < 0
    denominator = F(1, 10**11)*ln(1/w)[1]
    cost = (prune*ln(1/(s*w))[1]+F(1, 10**11)*ln(2)[1]+F(1, 10**15))/(1-prune) + denominator
    tail = ln(s)[0]/10000 - cost
    assert cost < F(95, 10**11) and tail > F(84, 10**11)
    masses = [F(comb(15, j)*3**(15-j), 4**15) for j in range(16)]
    fair_loss = sum(min(i, j)*pi*pj for i,pi in enumerate(masses) for j,pj in enumerate(masses))
    assert fair_loss > F(2817, 1000)
    skip = F(1041, 1000*59522)+F(1, 10**5)
    assert F(28135, 10000)/(1-skip) < F(2814, 1000)
    return tuple(map(float, (volume, gap, cost, tail, fair_loss)))


def pinned_partitions():
    # Seven retained rows have a genuine long dependency when a boundary is pinned.
    rows = (0b000000011, 0b000000110, 0b000001100, 0b000011000,
            0b000110000, 0b001100000, 0b011000000)
    n = 8
    boundaries = ((0,7), (0,3,7), (2,4,6), (0,1,2,3,4,5,6,7))
    high = F(4, 5)
    characters = [row_sum(rows, e) for e in range(1 << len(rows))]
    kernel_sum = sum(high**e.bit_count() for e, v in enumerate(characters) if not v)
    cells = 0
    for group in boundaries:
        mask = sum(1 << j for j in group)
        terms = tuple((e,v) for e,v in enumerate(characters) if not v & ~mask)
        distance = min(e.bit_count() for e,v in terms if e)
        projected = sum(high**e.bit_count() for e,v in terms)
        assert projected <= (1 << len(group))*kernel_sum
        for h, activity in product((0, 5, 37, 127), (F(1, 4), F(3, 5))):
            weights = {}
            for x in range(1 << n):
                miss = sum(parity(x&r) ^ (h >> i & 1) for i,r in enumerate(rows))
                weight = (1-activity)**miss * (1+activity)**(len(rows)-miss)
                pin = x & mask
                weights[pin] = weights.get(pin, 0)+weight
            for pin, weight in weights.items():
                polynomial = sum((-1)**(parity(e&h)^parity(pin&v))*activity**e.bit_count()
                                 for e,v in terms)
                assert polynomial == weight / (1 << (n-len(group)))
                assert abs(polynomial-1) <= (activity/high)**distance*(projected-1)
                cells += 1
    return cells


def signed_stars():
    """Sixty of 61 sites per star, two old words deliberately favor opposite orientations."""
    rng = Random(933711)
    stars = []
    for omitted in list(range(1, 62))+list(range(1, 8)):
        even = [v for v in range(2, 62, 2) if v != omitted]
        odd = [v for v in range(1, 62, 2) if v != omitted]
        rng.shuffle(even)
        rng.shuffle(odd)
        pairs = list(zip(even, odd))
        if len(odd) > len(even):
            pairs.append(tuple(odd[-2:]))
        rng.shuffle(pairs)
        slots = []
        for j, (a, b) in enumerate(pairs):
            slots.extend((a, -b) if j % 2 else (-a, b))
        slots[0] = abs(slots[0])
        assert len(set(map(abs, slots))) == 60 and sum(v < 0 for v in slots) == 29
        stars.append((len(stars), slots))
    return ordinary_rows(stars)


def native_fibers(decorated):
    rng = Random(11983+decorated)
    old = signed_stars()
    printed, hide = transformed([r for block in print_native(old, decorated)[2] for r in block], rng)
    source, kind, mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(source)
    names = {v:j for j,v in enumerate(checks.sites)}
    masks = [sum(1 << names[abs(a)] for a in checks.slots[p]) for p in checks.pivots]
    h = odd_target(checks.model.rows, checks.pivots)
    n = len(names)
    _, kept = near_square_sample(masks, n, rng)
    equations = tuple(masks[i] for i in kept)
    records = tuple((masks[i], h >> i & 1) for i in kept)
    assert (n, len(kept), len(masks)) == (61, 64, 68)
    old_sites = {abs(hide[v]):v for v in range(1, 62)}

    def named(bad):
        bits = 0
        for site, j in names.items():
            old_v = old_sites[abs(mapping[site])]
            original_bit = old_v % 2 if bad else 1
            mapped_bit = original_bit ^ (hide[old_v] < 0) ^ (mapping[site] < 0)
            bits |= (1-mapped_bit) << j
        return bits

    def profile(x):
        return sum(parity(x&r) << j for j,r in enumerate(equations))

    def best_in_fiber(target):
        particular, basis = binary_system([(r, target >> j & 1) for j,r in enumerate(equations)], n)
        if particular is None:
            return None
        best_score, best_word = len(old)+1, None
        for k in range(1 << len(basis)):
            x = particular ^ row_sum(basis, k)
            assert profile(x) == target
            score, word = checks.round_word({v:1+2*(x >> j & 1) for v,j in names.items()})
            if score < best_score:
                best_score, best_word = score, word
        return best_score, best_word, 1 << len(basis)

    honest, adverse = named(False), named(True)
    assert profile(honest) == sum(bit << j for j,(_,bit) in enumerate(records))
    hot, _, _ = affine_subset_draw(records, n, grid_weight(2666), rng)
    results = []
    for word in (honest, adverse, hot):
        score, lifted, size = best_in_fiber(profile(word))
        physical = _physical_word(printed, source, kind, mapping, lifted, score)
        assert literal_score(printed, physical) == score
        results.append((size, score))
    assert results[0][1] == 0 and 32*results[1][1] >= 3*len(old)
    # A change of one independent received parity can improve an optimal exterior.
    choices = [best_in_fiber(profile(adverse) ^ (1 << i)) for i in range(len(kept))]
    scores = [item[0] for item in choices if item is not None]
    assert 0 < min(scores) < results[1][1]
    return len(printed), results, (len(scores), min(scores))


if __name__ == "__main__":
    print("Syndrome edit cost, aligned shell gap, tilt cost, tail rate, fair native mean", numerical_margins())
    print("Exactly pinned signed site sums", pinned_partitions())
    for kind in (False, True):
        print("Complete native rows, three whole fibers and best one-parity repair", native_fibers(kind))
