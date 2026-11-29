"""Literal clone tables, actual spread expectations and sharp limited-independence controls."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_shared_bits_and_large_compact_components import paired_slot_table
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from limited_independence_on_named_component_words import site_masks, translated_word
from packing_extreme_pivot_profiles import H0
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents
from witness_pencils import rank


def slot_cost(truths):
    # Six free slots in three rows. One further positive and two negative rows are critical.
    return min(1+(not any(truths[:2]))+(not any(truths[2:4])), 2+(not any(truths[4:])))


def tuple_prices():
    tuples = list(product(range(2), repeat=6))
    masks = [sum(coordinate << j for j,coordinate in enumerate(t)) for t in tuples]
    # Each integer is the mean numerator on 64 retained tuples for one literal cloud word.
    slot_value = [slot_cost(tuple((word >> j) & 1 for j in range(6))) for word in range(64)]
    fair = sum(slot_value)
    counted = 0
    for clouds in product(range(4), repeat=6):
        left = sum((v & 1) << j for j,v in enumerate(clouds))
        right = sum((v >> 1) << j for j,v in enumerate(clouds))
        losses = [slot_value[(left & ~m) | (right & m)] for m in masks]
        demands = [Q((2-clouds[j].bit_count())*(2-clouds[j+1].bit_count()), 4)
                   for j in (0, 2, 4)]
        independent = sum(min(1+a+b, 2+c)*prod(p if v else 1-p for p,v in zip(demands,(a,b,c)))
                          for a,b,c in product(range(2), repeat=3))
        assert sum(losses) == 64*independent
        assert abs(sum(losses)-fair) <= 32*sum(abs(v.bit_count()-1) for v in clouds)
        # Deleting one specified tuple changes a normalized [0,1] price by its mass.
        assert abs(64*(sum(losses)-losses[13])-63*sum(losses)) <= 3*63
        counted += len(losses)
    return counted, Q(fair,64)


def independent_copies():
    # Three distinct component slots, three copies. A 15+15 star with 27 fixed rows
    # gives the same price as slot_cost. Every component copy has a genuine two-bit word.
    perms = list(permutations(range(3)))
    rng = Random(458)
    comparisons = switches = 0
    for _ in range(64):
        words = [tuple(rng.randrange(4) for _ in range(3)) for _ in range(3)]

        def price(a,b,c):
            return min(1+(a==0)+(b==0), 2+(c==0))

        projected = sum(price(*v) for v in product(*words))
        tally = 0
        for pp in product(perms, repeat=3):
            costs = [price(*(words[j][pp[j][i]] for j in range(3))) for i in range(3)]
            tally += sum(costs)
            changed = [price(words[0][pp[0][1-i]], words[1][pp[1][i]], words[2][pp[2][i]])
                       for i in range(2)]
            assert abs(sum(changed)-sum(costs[:2])) <= 2
            comparisons += 3
            switches += 1
        assert 27*tally == 3*len(perms)**3*projected
    return comparisons, switches


def moment_controls():
    checked = 0
    for n in range(1, 23):
        for d in range(1, 6):
            pairing = prod(range(1, 2*d, 2))
            for good in range(1,n+1):
                counts = [comb(good,j) for j in range(good+1)]
                moment = sum(counts[j]*(2*j-good)**(2*d) for j in range(good+1))
                assert moment <= 2**good * pairing * n**d
                # Remaining sites may have maximally adversarial fixed values.
                for j in range(good+1):
                    for missing_ones in (0, n-good):
                        assert abs(2*(j+missing_ones)-n) <= abs(2*j-good)+(n-good)
                        checked += 1
    assert H0-Q(3,32)-21*Q(1,2**25) > Q(1,8000)
    spread_eta = Q(1,2**45)
    price = (H0-Q(3,32))/8
    assert 40*spread_eta < price**2/16
    assert H0-Q(3,32)-21*spread_eta-price > Q(1,8000)
    return checked, Q(2**36,2*8000**2)


def binary_masks():
    restrictions = marginal_cells = 0
    for n in range(1, 17):
        for order in range(1, min(7,n)+1):
            columns, bits = site_masks(n, order)
            for size in range(1, order+1):
                for group in combinations(columns, size):
                    assert rank(group) == size
                    restrictions += 1
            if n <= 5:
                for sites in combinations(range(n), order):
                    counts = Counter(tuple((r & columns[j]).bit_count() % 2 for j in sites)
                                     for r in range(1 << bits))
                    assert list(set(counts.values())) == [1 << (bits-order)]
                    marginal_cells += len(counts)
    return restrictions, marginal_cells


def native_words():
    rows, _, _ = paired_slot_table()
    rng = Random(850)
    results = []
    for decorated in (False, True):
        _,_,blocks = print_native(rows, decorated)
        printed,_ = transformed([row for block in blocks for row in block], rng)
        recovered, style, mapping = recover_printed_junctions(printed)
        model = ExteriorComponents(recovered)
        sites = {v for c in model.sites.values() for v in c}
        reference = named_two_sat(sites, [row[1:] for row in model.rows])
        assert reference is not None
        max_sites = max(map(len, model.sites.values()))
        for order in (2, 5):
            columns, bits = site_masks(max_sites, order)
            scores = []
            for seed in (0, rng.getrandbits(bits)):
                word = translated_word(model, reference, columns, seed)
                objective = literal_score(recovered, word)
                full = _physical_word(printed, recovered, style, mapping, word, objective)
                assert literal_score(printed, full) == objective
                scores.append(objective)
            assert scores[0] == 0
            results.append((len(printed), order, bits, tuple(scores)))
    return results


if __name__ == "__main__":
    print("literal tuple prices and the independent fair mean", tuple_prices(), flush=True)
    print("whole-copy comparator terms and switched losses", independent_copies(), flush=True)
    print("biased clone endpoints and conservative tail exponent", moment_controls(), flush=True)
    print("ranks of all local restrictions and enumerated marginal cells", binary_masks(), flush=True)
    print("received native rows, independence orders, seed lengths and actual losses", native_words(), flush=True)
