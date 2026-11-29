"""Check the signed socket bounds, the cold subset law and the original printed scores."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_full_restriction_temperature_margins import log_interval
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import (
    COLD_CELL, LAST_HOT_CELL, HardEquations, cold_observation, hot_row_probability,
)
from included_rows_at_one_common_sat_temperature import grid_weight
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from shortened_currents_and_sampled_star_equations import near_square_sample
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def ln(x):
    """Bound a rational natural logarithm after reducing its mantissa to [1,2]."""
    x = F(x)
    power = x.numerator.bit_length() - x.denominator.bit_length()
    scaled = x / F(2) ** power
    if scaled < 1:
        scaled *= 2
        power -= 1
    a, b = log_interval(scaled)
    l, u = log_interval(F(2))
    return a + min(power*l, power*u), b + max(power*l, power*u)


def shell_constants():
    density, activity = F(1040001, 10**6), F(94738, 10**5)
    w_hot = grid_weight(LAST_HOT_CELL)
    next_w = grid_weight(LAST_HOT_CELL + 1)
    assert (1-w_hot)/(1+w_hot) < activity < (1-next_w)/(1+next_w)
    assert 2*density*activity*F(98, 100)**58 < 1
    assert 120*density*activity*F(98, 100)**59/(1+activity) > 17
    hot_slack = ln(2)[0] - density*ln(1+activity)[1]
    assert hot_slack > F(2, 5)**17
    # At orders 30 and 60, the middle shell uses I(y) >= y^2/2.
    assert 2*density*F(97, 100)**28 < 1
    assert 60*density*F(97, 100)*F(97, 100)**29/2 > 12
    assert F(10, 27)**12 < F(7, 10**6)
    cold_tests = []
    for w, q in product((F(1, 256), grid_weight(COLD_CELL)), (F(0), F(1, 1025))):
        s = F(3, 2)
        a, b = (1-s*w)/(1+s*w), (s-w)/(s+w)
        # The geometric mean at alignment one, divided by the value at zero.
        ratio_power = (1+a)**(q.denominator-q.numerator)*(1-b)**q.numerator
        assert F(197, 100)**q.denominator < ratio_power < F(2)**q.denominator
        gradient = (1-q)*a/(1+a) - q*b/(1-b)
        assert 2*F(197, 100)*gradient > (1-q)*a-q*b > 0
        assert density*ln(F(197, 100))[0] > ln(2)[1]
        allowance = F(7, 10**6) + F(1, 10**6)*ln(2)[1]
        allowance += ln(256)[1]*(F(1, 10**7) + F(1, 10**8) + F(1, 10**7))
        assert allowance < F(9, 10**6)
        assert ln(s)[0] / 10000 - allowance > F(3, 10**5)
        cold_tests.append(float(allowance))
    return float(hot_slack), cold_tests


def transition_and_decision():
    deleted, honest = F(1, 10**8), F(1, 10**8)
    site_ratio = F(25, 26)/(1-deleted)
    wa = grid_weight(LAST_HOT_CELL)
    departures = []
    for j, target in ((2667, F(3, 10000)), (2668, F(13, 1000))):
        w = grid_weight(j)
        pressure = ln(2/(1+w))[0] - site_ratio*ln(2)[1] - honest*ln(1/w)[1]
        gap = pressure/ln(wa/w)[1] - (wa/(1+wa)-w/(1+w))
        assert gap > target
        departures.append(float(gap))
    miss = F(285, 100000) + deleted
    hit = F(5035, 10000)
    divergence = miss*ln(miss/(1-hit))[0] + (1-miss)*ln((1-miss)/hit)[0]
    no_margin = divergence - F(25, 26)*ln(2)[1]
    assert no_margin > F(1, 10000)
    thresholds = []
    for q, tol, threshold in ((F(0), F(12, 10000), F(15, 10000)),
                              (F(1, 1025), F(7, 10000), F(19, 10000))):
        assert q+F(101, 10**6)+tol < threshold < F(285, 100000)-tol
        thresholds.append(float(threshold))
    retained_mass = (1-grid_weight(COLD_CELL))*(1-F(1, 1025)-F(101, 10**6))
    assert retained_mass > F(9948, 10000) > site_ratio + F(33, 1000)
    return departures, float(no_margin), thresholds, float(retained_mass)


def exact_fibers(rng):
    total = 0
    for data in ((1, 2, 3, 4, 5, 6, 7), (1, 1, 2, 3, 4, 7), (3, 6, 5, 2)):
        m, n = len(data), 3
        for h in range(0, 1 << m, 7):
            records = [(row, h >> i & 1) for i, row in enumerate(data)]
            errors = [sum((sign ^ parity(row & x)) << i for i, (row, sign) in enumerate(records))
                      for x in range(1 << n)]
            for w in (F(1, 4), F(3, 5), F(1)):
                masses = [w**err.bit_count() / (1 << n) for err in errors]
                joint = [F(0)]*(1 << n)
                miss = [F(0)]*m
                for selected in range(1 << m):
                    fiber = HardEquations(records, n, selected)
                    fits = [x for x, err in enumerate(errors) if not err & selected]
                    assert fiber.uniform_mass() == F(len(fits), 1 << n)
                    term = fiber.partition_term(m, w)
                    if fits:
                        assert fiber.draw(rng) in fits
                        for x in fits:
                            joint[x] += term/len(fits)
                        for i, record in enumerate(records):
                            miss[i] += term*fiber.miss_probability(record)
                    total += 1
                assert joint == masses
                assert miss == [sum(p for p, err in zip(masses, errors) if err >> i & 1)
                                for i in range(m)]
                if w == F(1, 4):
                    assert hot_row_probability(records, 0, w) == F(1, 5)
    return total


def signed_pool_test():
    # Two clones per type, one socket of each sign per clone. Track the first type
    # and one other varied type, holding the last two pairs at their exact counts.
    shape = ((1, 2, 3, 4), (-1, -2, -3, -4))
    pools = (1, -1, 2, -2)
    permutations = ((0, 1), (1, 0))
    counts = Counter()
    selected = (0, 2, 3)
    for order in product(permutations, repeat=4):
        placement = {key: (0, 1) for key in (3, -3, 4, -4)}
        placement.update(zip(pools, order))
        lift = SocketLift(shape, 2, 2, placements=placement, by_sign=True)
        scopes = [sum(1 << (v-1) for v in row) for row in lift.labels]
        for x in range(16):
            bits = tuple(parity(scopes[j] & x) for j in selected)
            counts[x, bits] += 1
    # Independent socket placements conditioned at the four mode counts give
    # exactly the first table, including dependence across the selected rows.
    separate = Counter()
    for word in range(256):
        pairs = [tuple((word >> (2*i+j)) & 1 for j in range(2)) for i in range(4)]
        if any(sum(pair) != 1 for pair in pairs):
            continue
        for x in range(16):
            bits = []
            for j in selected:
                sign = j//2
                a, b = pairs[sign][j%2], pairs[2+sign][j%2]
                bits.append(((x >> a) ^ (x >> (2+b))) & 1)
            separate[x, tuple(bits)] += 1
    assert separate == counts
    terms = 0
    for h, e, x in product(range(8), range(8), range(16)):
        left = right = F(0)
        for values in product(range(2), repeat=3):
            mask = sum(bit << j for j, bit in enumerate(values))
            clean = mask ^ h
            val = F(1, 4)**(clean ^ e).bit_count()*F(3, 2)**clean.bit_count()
            left += counts[x, values]*val
            right += separate[x, values]*val
            terms += 1
        assert left == right
    return len(counts), terms


def literal_sixty_port_prices(rng):
    literal_factors = 0
    envelope_tests = 0
    for w in (F(1, 256), grid_weight(COLD_CELL)):
        s = F(3, 2)
        a, b = (1-s*w)/(1+s*w), (s-w)/(s+w)
        for q in (F(0), F(1, 1025)):
            total, flipped = q.denominator, q.numerator
            ratio_power = (1+a)**(total-flipped)*(1-b)**flipped
            low, high = 0, 10**7
            while high-low > 1:
                mid = (low+high)//2
                if (1+F(mid, 10**7))**total < ratio_power:
                    low = mid
                else:
                    high = mid
            tau_upper = F(high, 10**7)
            for root, sign in product(range(81), (-1, 1)):
                r = F(root, 80)
                v = sign*r*r
                assert (1+a*v)**(total-flipped)*(1-b*v)**flipped <= (1+tau_upper*r)**total
                envelope_tests += 1
    for _ in range(60):
        # Exact enumeration by parity convolution sums all 2^60 old bit choices.
        biases = [F(rng.choice((-1, 1))*rng.randrange(1, 8), 7) for _ in range(60)]
        even, odd = F(1), F(0)
        for signed_mean in biases:
            p = (1-signed_mean)/2
            even, odd = even*(1-p)+odd*p, odd*(1-p)+even*p
        v = prod(biases)
        assert even-odd == v
        for w, s in product((F(1, 256), F(1, 4)), (F(1), F(3, 2))):
            correct = even + s*w*odd
            flipped = w*even + s*odd
            assert correct == ((1+s*w)+(1-s*w)*v)/2
            assert flipped == ((s+w)-(s-w)*v)/2
            literal_factors += 2
        t = F(94738, 10**5)
        assert (1+t*abs(v))**60 <= prod(1+t*abs(x)**60 for x in biases)
    return literal_factors, envelope_tests


def conditional_noise(rng):
    trials = 0
    data = (1, 3, 2, 4, 6, 5, 7)
    q, m = F(1, 8), len(data)
    for fixed in range(1 << m):
        first = rng.randrange(m)
        for val in (0, 1):
            second = (first+1+val) % m
            for reply in (0, 1):
                read = (1 << first) | (1 << second)
                answers = (val << first) | (reply << second)
                selected = ((1 << m)-1) ^ (1 << ((fixed+val+reply) % m))
                rows = [data[i] for i in range(m) if selected >> i & 1]
                homogeneous = HardEquations([(a, 0) for a in rows], 3, (1 << len(rows))-1)
                nullity = len(rows) - (3-len(homogeneous.basis))
                chance = F(0)
                for e in range(1 << m):
                    if e & read != answers:
                        continue
                    obs = fixed ^ e
                    sys = HardEquations([(a, obs >> i & 1) for i, a in enumerate(data)],
                                        3, selected)
                    if sys.particular is not None:
                        k = (e & ~read).bit_count()
                        chance += q**k*(1-q)**(m-2-k)
                assert chance <= (1-q)**max(0, nullity-2)
                trials += 1
    return trials


def native_draws(decorated, rng):
    star = tuple(v if v % 2 else -v for v in range(1, 61))
    rotated = tuple(star[(j+7) % 60] for j in range(60))
    base = (star, tuple(-v for v in star), rotated, tuple(-v for v in rotated))
    sockets = SocketLift(base, 32, 64, rng=rng, by_sign=True)
    old = ordinary_rows(tuple(sockets.materialize()))
    printed, _ = transformed([r for block in print_native(old, decorated)[2] for r in block], rng)
    source, kind, mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(source)
    names = {v: j for j, v in enumerate(checks.sites)}
    rows = [sum(1 << names[abs(lit)] for lit in checks.slots[p]) for p in checks.pivots]
    assert len(rows) == 128 and len(names) == 120
    assert all(row.bit_count() == 60 for row in rows)
    target = odd_target(checks.model.rows, checks.pivots)
    _, keep = near_square_sample(rows, len(names), rng)
    assert len(keep) == 125
    reference = [(rows[i], target >> i & 1) for i in keep]
    full = (1 << len(keep))-1
    assert HardEquations(reference, len(names), full).particular is not None
    w = F(1, 256)
    results = []
    for damaged in (0, 1 << rng.randrange(len(keep))) * 3:
        received = [(row, sign ^ (damaged >> i & 1)) for i, (row, sign) in enumerate(reference)]
        # Rejection in the finite control is exact: accept a Bernoulli(w/(1+w))
        # error precisely when it is a received syndrome, then draw its uniform lift.
        for attempts in range(1, 50000):
            errors = sum((rng.randrange(257) == 0) << i for i in range(len(keep)))
            candidate = [(row, sign ^ (errors >> i & 1)) for i, (row, sign) in enumerate(received)]
            fiber = HardEquations(candidate, len(names), full)
            if fiber.particular is not None:
                break
        else:
            raise AssertionError("exact finite cold draw exceeded the regression budget")
        x = fiber.draw(rng)
        assert all((parity(x & row) ^ s) == (errors >> i & 1)
                   for i, (row, s) in enumerate(received))
        colors = {v: 1+2*((x >> j) & 1) for v, j in names.items()}
        cost, raw = checks.round_word(colors)
        word = _physical_word(printed, source, kind, mapping, raw, cost)
        assert literal_score(printed, word) == literal_score(source, raw) == cost
        results.append((attempts, errors.bit_count(), (damaged ^ errors).bit_count(), cost))
    addr = []
    def reader(records, i, value):
        addr.append((i, value))
        return F(1, 5)
    assert cold_observation(reference, reader, rng) == F(1, 5)
    assert len(addr) == 1 and addr[0][1] == grid_weight(COLD_CELL)
    return len(printed), len(keep), 3*len(source)/32, results


if __name__ == "__main__":
    rng = Random(73198642)
    print("Hot shell slack and four signed cold log allowances", shell_constants())
    print("Next two gaps, far exponent, decision thresholds and hard mass", transition_and_decision())
    print("Exact signed hard sets with literal named mass checks", exact_fibers(rng))
    print("Conditioned socket table entries and tilted parity scores", signed_pool_test())
    print("Literal sixty-port factors and signed alignment envelopes",
          literal_sixty_port_prices(Random(569772)))
    print("Adaptive two-read noise conditional bounds", conditional_noise(rng))
    for kind in (False, True):
        print("Native rows, included rows, cutoff and six exact cold words", native_draws(kind, rng))
