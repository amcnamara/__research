"""Check noise-slice Fourier masses, signed socket occupancy and both native SAT outputs."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, cosh, exp, log, tanh
from random import Random

from check_genuine_hot_sat_rows_and_one_cold_temperature import ln
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_whole_retained_fibers_at_the_sat_temperature_transition import entropy_upper, signed_stars
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import (
    HardEquations, LAST_ARBITRARY_CENTER_NOISY_CELL, affine_subset_draw, hot_row_probability,
)
from included_rows_at_one_common_sat_temperature import grid_weight
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from shortened_currents_and_sampled_star_equations import near_square_sample
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def activity(j):
    w = grid_weight(j)
    return (1-w)/(1+w)


def entropy_lower(z):
    return z*ln(1/z)[0]+(1-z)*ln(1/(1-z))[0]


def grid_prices():
    cp = F(26, 25)+F(1, 10**11)
    q, eta = F(1, 1025), F(1, 10**11)
    t1, under = F(96152, 10**5), F(99999, 10**5)
    assert activity(2903) < t1 < under/cp < activity(2904)
    assert 2*under*F(98, 100)**58 < 1 and 60*under*F(98, 100)**59 > 17
    assert (1-under)*ln(2)[0] > F(10, 27)**17
    assert activity(2694)*(1-2*q) < F(94738, 10**5) < activity(2695)*(1-2*q)
    t2 = activity(2775)+F(1, 10**6)
    fourier = (ln(1+t2*t2)[1]+ln(2)[1]-entropy_lower(q-eta))/2-ln(2)[0]/cp
    assert fourier + F(10, 27)**24 < -F(11, 10**6)
    t = activity(2776)
    assert (ln(1+t*t)[0]+ln(2)[0]-entropy_upper(q))/2-ln(2)[1]*F(25, 26) > F(1, 10**5)
    assert 29*ln(F(1, 1000))[1]+30*ln(60*cp)[1]-29 < -100
    for lo, hi in ((F(1, 1000), F(1, 100)), (F(1, 100), F(1, 10)), (F(1, 10), F(1, 5))):
        a = 120*cp*lo
        assert entropy_upper(hi)+ln((1+1/(1+a+a*a/2))/2)[1]/cp < 0

    def aligned(j, tilt):
        w = grid_weight(j)
        base = (1-q)*ln((1+tilt*w)/2)[1]+q*ln((w+tilt)/2)[1]
        lower = q*ln(w)[0]-base
        base = (1-q)*ln((1+tilt*w)/2)[0]+q*ln((w+tilt)/2)[0]
        upper = q*ln(w)[1]-base
        return cp*lower-ln(2)[1], cp*upper-ln(2)[0]

    tilt = F(4001, 4000)
    warm_gap = aligned(2777, 1)[1]
    cold_gap = aligned(2778, tilt)[0]
    assert warm_gap < -F(2235, 10**8) and cold_gap > F(21, 10**7)
    assert 1-q*tilt*256-(1-q)*tilt*grid_weight(2667) > F(7, 10)
    assert 1/(F(939, 1000)+1) < F(7, 10)
    assert q*256 < (1-q)/(1+tilt*grid_weight(2667))
    assert aligned(2667, 1)[0] > cp*ln(F(1939, 1000))[1]-ln(2)[0]
    assert abs(grid_weight(2777)-grid_weight(2778)) > 0
    tau = F(939, 1000)
    assert 60*cp*tau*F(994, 1000)**29/(1+tau) > 24
    assert entropy_upper(F(15, 1000))+cp*ln((1+tau*F(994, 1000)**30)/(1+tau))[1] < 0
    assert F(1, 2)-cp*F(97, 100)**28 > F(1, 20)
    slope = F(21, 10**6)
    assert slope*slope/(4*F(49, 100)) < F(23, 10**11)
    assert warm_gap+F(10, 27)**24 < -slope
    assert F(28171, 10000)*(1-F(1041, 1000*59522))-F(3, 1000)-F(28135, 10000) > F(54, 10**5)
    prune = F(25, 10**11)
    overhead = F(1041, 1000)*(eta*ln(256)[1]+prune*ln(1/(1-activity(2777)))[1])
    assert slope/10000-F(23, 10**11)-overhead > F(1, 10**9)
    assert F(10, 27)**24 < F(5, 10**11)
    cold_cost = (F(5, 10**11)+eta*(ln(2)[1]+ln(256*tilt)[1])+prune*ln(256)[1])/(1-prune)
    cold_cost += 5*eta*ln(256)[1]
    assert ln(tilt)[0]/10000-cold_cost > F(2, 10**8)
    return tuple(map(float, (fourier, warm_gap, cold_gap, overhead, ln(tilt)[0]/10000-cold_cost)))


def slice_character(n, weight, j):
    return F(sum((-1)**i*comb(j, i)*comb(n-j, weight-i)
                 for i in range(max(0, weight+j-n), min(j, weight)+1)), comb(n, weight))


def slices_and_dependent_sets():
    slice_cells = 0
    for n in range(1, 19):
        for d in range(n+1):
            values = [slice_character(n, d, j) for j in range(n+1)]
            assert sum(comb(n, j)*v*v for j,v in enumerate(values)) == F(1 << n, comb(n, d))
            if n <= 9:
                words = [u for u in range(1 << n) if u.bit_count() == d]
                for j,v in enumerate(values):
                    mask = (1 << j)-1
                    assert v == F(sum((-1)**parity(mask&u) for u in words), len(words))
            slice_cells += len(values)
    rows = (3, 6, 5, 9, 10, 12, 15)
    m = len(rows)
    images = [sum(parity(x&r) << i for i,r in enumerate(rows)) for x in range(16)]
    dual = [b for b in range(1, 1 << m) if not row_sum(rows, b)]
    groups = (15, 112)
    checks = 0
    for t in (F(3, 5), F(4, 5)):
        weights = [F(0)]*(1 << m)
        dep = 0
        for k in range(1 << m):
            active = {v&k for v in images}
            factor = (1 << k.bit_count())//len(active)
            if factor == 1:
                continue
            prob = t**k.bit_count()*(1-t)**(m-k.bit_count())
            dep += prob
            for h in range(1 << m):
                if h&k in active:
                    weights[h] += prob*factor
        for d,e in product(range(5), range(4)):
            noises = [x for x in range(1 << m) if (x&15).bit_count()==d and (x&112).bit_count()==e]
            for h in (0, 7, 50, 127):
                direct = sum(weights[h^x] for x in noises)/len(noises)
                spectrum = [t**b.bit_count()*slice_character(4, d, (b&groups[0]).bit_count())
                            *slice_character(3, e, (b&groups[1]).bit_count()) for b in dual]
                assert direct == dep+sum((-1)**parity(h&b)*v for b,v in zip(dual,spectrum))
                assert direct <= dep+sum(map(abs,spectrum))
                checks += len(noises)
    return slice_cells, checks


def occupied_sockets():
    cells = 0
    for n, cap in ((3, 2), (4, 2), (3, 3)):
        size = n*cap
        counts = Counter()
        for selected in range(1 << size):
            odd = sum(parity(selected & (((1<<cap)-1) << (j*cap))) << j for j in range(n))
            counts[selected.bit_count(), odd] += 1
        for left,right in product(range(size+1), repeat=2):
            probs = [F(sum(counts[left,u]*counts[right,v^u] for u in range(1 << n)),
                       comb(size,left)*comb(size,right)) for v in range(1 << n)]
            assert sum(probs) == 1
            for y in (F(1), F(3, 2), F(2)):
                densities = (F(left,size), F(right,size))
                if any((1+y)*p >= 1 for p in densities):
                    continue
                signs = [((1-(1+y)*p)/(1+(y-1)*p))**cap for p in densities]
                even = (1+signs[0]*signs[1])/2
                factor = F(1)
                for p,k in zip(densities,(left,right)):
                    mode = comb(size,k)*p**k*(1-p)**(size-k)
                    factor *= (1+(y-1)*p)**size/y**k/mode
                assert all(value <= even**n*factor for value in probs)
                cells += len(probs)

    def convex_price(lam):
        if lam == 0:
            return 0.0
        lo, hi = 0.0, lam+1
        for _ in range(55):
            z = (lo+hi)/2
            if z*tanh(z) < lam:
                lo = z
            else:
                hi = z
        z = (lo+hi)/2
        return lam*log(lam)-lam+log(cosh(z))-lam*log(z)

    prices = [convex_price(x/32) for x in range(2049)]
    assert all(2*b <= a+c+1e-12 for a,b,c in zip(prices,prices[1:],prices[2:]))
    assert all(v <= log((1+exp(-2*j/32))/2)+1e-12 for j,v in enumerate(prices))
    return cells, len(prices)


def native_outputs(decorated, cells=(2667, 2775, 2777, 2778), *,
                   last_affine=LAST_ARBITRARY_CENTER_NOISY_CELL, seed=221338):
    rng = Random(seed+decorated)
    old = signed_stars()
    printed, _ = transformed([r for block in print_native(old, decorated)[2] for r in block], rng)
    source, kind, mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(source)
    names = {v:j for j,v in enumerate(checks.sites)}
    masks = [sum(1 << names[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    target = odd_target(checks.model.rows, checks.pivots)
    _, keep = near_square_sample(masks, len(names), rng)
    clean = tuple((masks[i],target >> i & 1) for i in keep)
    damaged = rng.randrange(len(keep))
    records = tuple((r, b^(i==damaged)) for i,(r,b) in enumerate(clean))
    result = []
    for j in cells:
        w = grid_weight(j)
        if j <= last_affine:
            assert hot_row_probability(records, damaged, w, noisy=True) == w/(1+w)
            x, _, _ = affine_subset_draw(records, len(names), w, rng)
        else:
            # Independently sample the exact miniature law by conditioning Bernoulli errors.
            for _ in range(50000):
                equations = [(r, b^(rng.randrange(w.numerator+w.denominator)<w.numerator))
                             for r,b in records]
                fiber = HardEquations(equations, len(names), (1 << len(keep))-1)
                if fiber.particular is not None:
                    x = fiber.draw(rng)
                    break
            else:
                raise AssertionError("finite conditional-law control exceeded its bound")
        got, original = [sum(parity(x&r)^b for r,b in rec) for rec in (records,clean)]
        assert abs(got-original) == 1
        score, raw = checks.round_word({v:1+2*(x >> i & 1) for v,i in names.items()})
        word = _physical_word(printed, source, kind, mapping, raw, score)
        assert literal_score(printed,word) == literal_score(source,raw) == score
        result.append((j,got,original,score))
    return len(printed), len(keep), result


if __name__ == "__main__":
    print("Damped coefficient, two aligned gaps, hot and cold allowances", grid_prices())
    print("Noise-slice coefficients and independently averaged dependent sets", slices_and_dependent_sets())
    print("Tilted signed occupancy bounds and convex prices", occupied_sockets())
    for kind in (False, True):
        print("Received, clean and full native losses at four cells", native_outputs(kind))
