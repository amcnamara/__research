"""Compare affine proposals with all named Gibbs atoms, including rare planted words."""

from fractions import Fraction as F
from random import Random

from check_genuine_hot_sat_rows_and_one_cold_temperature import ln
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_sat_loss_at_five_row_junctions import print_native
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import affine_subset_draw
from included_rows_at_one_common_sat_temperature import grid_weight
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from shortened_currents_and_sampled_star_equations import near_square_sample
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def endpoint_prices():
    t0 = F(94738, 100000)
    assert 1-grid_weight(2174) < t0 < 1-grid_weight(2175)
    w = grid_weight(2666)
    t, p = (1-w)/(1+w), 1-w
    old = F(1, 10**8)
    rank_ratio = F(25, 26)/(1-old)
    target_price = rank_ratio*ln(2)[1]-ln(1+t)[0]-old*ln(w)[0]
    size = F(965, 1000)
    below = size/(1-old)
    subset_price = (1-old)*(below*ln(below/p)[0]+(1-below)*ln((1-below)/(1-p))[0])
    nullity_price = (size-rank_ratio)*ln(2)[0]
    assert target_price < F(36, 10**6)
    assert min(subset_price, nullity_price)-target_price > F(106, 10**5)
    return float(target_price), float(subset_price), float(nullity_price)


def all_named_laws():
    atoms = subset_tests = 0
    largest_gap = F(0)
    for rows in ((1, 2, 4, 7), (3, 5, 6, 7, 2), (1, 1, 3, 2, 7, 6)):
        m = len(rows)
        for drop in (0, 1 << (m-1)):
            keep = [i for i in range(m) if not drop >> i & 1]
            masks = [rows[i] for i in keep]
            n = len(masks)
            kernel = [b for b in range(1 << n) if row_sum(masks, b) == 0]
            for h in range(1 << n):
                records = [(row, h >> i & 1) for i, row in enumerate(masks)]
                errs = [sum((parity(x & row)^bit) << i for i,(row,bit) in enumerate(records))
                        for x in range(8)]
                for w in (F(2, 3), F(1, 4), F(1, 32)):
                    t, p = (1-w)/(1+w), 1-w
                    excess = sum(t**b.bit_count() for b in kernel if b)
                    excess_p = sum(p**b.bit_count() for b in kernel if b)
                    signed = sum((-1)**parity(b & h)*t**b.bit_count() for b in kernel)
                    masses = [w**err.bit_count() for err in errs]
                    target = [val/sum(masses) for val in masses]
                    proposal = [F(0) for _ in errs]
                    cond_mean = [F(0) for _ in errs]
                    fallback = F(0)
                    for selected in range(1 << n):
                        size = selected.bit_count()
                        law = t**size*(1-t)**(n-size)
                        fits = [x for x, err in enumerate(errs) if not err & selected]
                        if not fits:
                            fallback += law
                        for x in fits:
                            proposal[x] += law/len(fits)
                            rank = 3-(len(fits).bit_length()-1)
                            cond_mean[x] += p**size*(1-p)**(n-errs[x].bit_count()-size)/2**(size-rank)
                        subset_tests += 1
                    for x in range(8):
                        assert proposal[x] == target[x]*signed*cond_mean[x]
                        assert cond_mean[x] >= 1-excess_p
                        proposal[x] += fallback/8
                        atoms += 1
                    assert sum(proposal) == 1
                    tv = sum(abs(a-b) for a,b in zip(proposal, target))/2
                    if excess < 1:
                        assert tv <= excess/(1-excess)
                    cost = sum(a*a/b for a,b in zip(target, proposal))
                    assert cost >= 1
                    if excess_p < 1:
                        assert cost <= 1/(signed*(1-excess_p))
                    largest_gap = max(largest_gap, tv)
    return atoms, subset_tests, float(largest_gap)


class PrescribedCoins:
    def __init__(self, selected, count, rng):
        self.selected = selected
        self.count = count
        self.index = 0
        self.rng = rng

    def getrandbits(self, width):
        i = self.index
        self.index += 1
        if i < self.count:
            return 0 if self.selected >> i & 1 else (1 << width)-1
        return self.rng.getrandbits(width)


def prescribed_exits(rng):
    count = 0
    for h in range(16):
        records = tuple((v, h >> i & 1) for i,v in enumerate((3, 5, 6, 7)))
        for selected in range(16):
            coins = PrescribedCoins(selected, 4, rng)
            x, got, fits = affine_subset_draw(records, 3, F(1, 3), coins)
            assert coins.index == 5 and got == selected
            possible = [y for y in range(8) if all(not (selected >> i & 1)
                        or parity(y & row) == bit for i,(row,bit) in enumerate(records))]
            assert fits == bool(possible)
            assert not fits or x in possible
            count += 1
    assert affine_subset_draw((), 3, F(1), rng)[1:] == (0, True)
    return count


def coherent_erasure():
    """Apply the exact conditional inverse rotation to every row of each joint state."""
    checks = 0
    for rows in ((1, 2, 4, 7), (3, 5, 6, 7, 2)):
        m = len(rows)
        for h in range(1 << m):
            for a, b in ((F(3, 5), F(4, 5)), (F(4, 5), F(3, 5))):
                for x in range(8):
                    errors = h ^ sum(parity(x & row) << i for i,row in enumerate(rows))
                    amps = [F(0) if k & errors else a**k.bit_count()*b**(m-k.bit_count())
                            for k in range(1 << m)]
                    norm = sum(y*y for y in amps)
                    for j in range(m):
                        if errors >> j & 1:
                            continue
                        for k in range(1 << m):
                            if k >> j & 1:
                                continue
                            other = k | (1 << j)
                            left, right = amps[k], amps[other]
                            amps[k] = b*left+a*right
                            amps[other] = -a*left+b*right
                    assert amps[0] == b**errors.bit_count() and not any(amps[1:])
                    assert amps[0]**2 == norm
                    checks += len(amps)
    return checks


def literal_outputs(rng, decorated):
    star = tuple(v if v % 2 else -v for v in range(1, 61))
    # A second shifted sixty-site scope keeps common sites and two private clouds.
    other = tuple((abs(v)+30)*(1 if v > 0 else -1) for v in star)
    base = (star, tuple(-v for v in star), other, tuple(-v for v in other))
    lift = SocketLift(base, 64, 128, rng=rng, by_sign=True)
    originals = ordinary_rows(tuple(lift.materialize()))
    printed, _ = transformed([r for block in print_native(originals, decorated)[2] for r in block], rng)
    source, kind, mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(source)
    names = {v:j for j,v in enumerate(checks.sites)}
    masks = [sum(1 << names[abs(lit)] for lit in checks.slots[p]) for p in checks.pivots]
    h = odd_target(checks.model.rows, checks.pivots)
    _, keep = near_square_sample(masks, len(names), rng)
    assert len(keep) == 125 and len(names) == 120
    scores = []
    for cell in (0, 2174, 2666):
        records = [(masks[i], h >> i & 1) for i in keep]
        records[0] = records[0][0], 1-records[0][1]
        x, selected, fits = affine_subset_draw(records, len(names), grid_weight(cell), rng)
        if fits:
            assert all(not selected >> i & 1 or parity(x & row) == bit
                       for i,(row,bit) in enumerate(records))
        colors = {v:1+2*(x >> j & 1) for v,j in names.items()}
        score, raw = checks.round_word(colors)
        physical = _physical_word(printed, source, kind, mapping, raw, score)
        assert literal_score(printed, physical) == score
        scores.append((cell, selected.bit_count(), fits, score))
    return len(printed), len(keep), scores


if __name__ == "__main__":
    rng = Random(762995317)
    print("Planted atom, conditional subset tail and nullity exponents", endpoint_prices())
    print("Named probabilities, hard subsets and largest finite TV", all_named_laws())
    print("Prescribed affine and fallback branch choices", prescribed_exits(rng))
    print("Exact coherent subset-register amplitude checks", coherent_erasure())
    for kind in (False, True):
        print("Native hot outputs at three addressed temperatures", literal_outputs(rng, kind))
