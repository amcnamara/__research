"""Verify the residual matching, per-group subset tilts and the two final noisy hot cells."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod

from check_genuine_hot_sat_rows_and_one_cold_temperature import ln
from check_where_observation_noise_moves_the_named_sat_transition import activity, native_outputs
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import (
    LAST_NOISY_HOT_CELL, hot_row_probability,
)
from included_rows_at_one_common_sat_temperature import grid_weight
from synthesizing_pauli_clause_updates import parity


def price_constants():
    cp = F(26, 25)+F(1, 10**11)
    qmin, qmax = F(1, 1025)-F(1, 10**11), F(1, 1025)+F(1, 10**11)
    top, tilt = activity(2777), activity(2777)+F(1, 10**6)
    tau_ln = (1-qmin)*ln(1+tilt)[1]+qmin*ln(1-tilt)[1]
    pressure = cp*tau_ln-ln(2)[0]
    assert pressure < -F(218, 10**7)
    wmin, wmax = (1-tilt)/(1+tilt), grid_weight(2775)
    assert ln(F(1939, 1000))[1] < (1-qmax)*ln(1+activity(2775))[0]+qmax*ln(1-activity(2775))[0]
    assert F(1939, 2000)*(1-wmax-qmax/wmin) > F(9, 10)
    assert tilt < 1-2*qmax
    assert F(3119, 100)**2/2020 > F(48, 100) > cp*F(98, 100)**52
    assert (30*cp)**2+30*cp < 1005
    tau = F(939, 1000)
    gradient = F(108, 30)*tau/(1+tau)*F(98, 100)**53
    assert gradient > F(57, 100)
    assert ln(F(566, 1000))[0] > -F(57, 100)
    assert -F(3119, 100)*(1-F(566, 1000)) < ln(F(14, 10**7))[0]
    assert F(14, 10**7)+F(1, 10**7)+30*cp*F(1, 10**8) < F(2, 10**6)
    v, u, r = F(956, 1000), F(95601, 10**5), F(958, 1000)
    assert tilt < v and v+F(1, 10**8) < u < r and r*cp < F(99999, 10**5)
    clock_cost = v*ln(top/tilt)[1]+(1-v)*ln((1-top)/(1-tilt))[1]
    assert clock_cost < -F(34, 10**9)
    assert activity(2903) < F(96152, 10**5) < activity(2904)
    assert activity(2904)*F(26, 25)*(1-F(25, 10**11)) > 1+F(1, 10**5)
    assert hot_row_probability(((1, 0),), 0, grid_weight(2777), noisy=True) > 0
    try:
        hot_row_probability(((1, 0),), 0, grid_weight(2778), noisy=True)
    except ValueError:
        pass
    else:
        raise AssertionError("the native passing cell is outside the estimator's interval")
    return tuple(map(float, (pressure, gradient, clock_cost)))


def signed_assignments(n, cap, count):
    """Exact endpoint tuples with multiplicities for distinct signed socket injections."""
    result = []
    for names in product(range(n), repeat=count):
        degrees = tuple(names.count(v) for v in range(n))
        if max(degrees) > cap:
            continue
        multiplicity = prod(factorial(cap)//factorial(cap-k) for k in degrees)
        result.append((names, degrees, multiplicity))
    return result


def exposed_matchings():
    n, cap = 3, 2
    states = signed_assignments(n, cap, 3)
    records = cases = joint = 0
    for external, limit in product((0, 2, 5), (2, 3)):
        groups = defaultdict(Counter)
        for (plus, dp, mp), (minus, dm, mm) in product(states, repeat=2):
            heavy = {v for v in range(n) if dp[v]+dm[v] > limit}
            both = tuple(v for pair in zip(plus,minus) for v in pair)
            marked = sum((v in heavy) << j for j,v in enumerate(both))
            keep = [j for j in range(len(both)) if not ((marked|external) >> j & 1)]
            left = tuple(both[j] for j in keep if not j % 2)
            right = tuple(both[j] for j in keep if j % 2)
            dl = tuple(left.count(i) for i in range(n))
            dr = tuple(right.count(i) for i in range(n))
            groups[dp,dm,marked,dl,dr][left,right] += mp*mm
        assert sum(sum(g.values()) for g in groups.values()) == (6*5*4)**2
        for (_,_,_,dl,dr), table in groups.items():
            nr = factorial(sum(dr))//prod(map(factorial, dr))
            nl = factorial(sum(dl))//prod(map(factorial, dl))
            assert len(table) == nl*nr and len(set(table.values())) == 1
            if nl > 1 and nr > 1:
                joint += 1
            for h in (0, 5):
                names_p, names_m = next(iter(table))
                width = len(names_p)+len(names_m)
                bits = (1, -1, 1)
                t = F(1, 3)
                direct = sum(count*prod(1+t*bits[v]*(-1)**(h >> j & 1)
                                        for j,v in enumerate(p+m))
                             for (p,m),count in table.items())/sum(table.values())
                expected = F(1)
                for d,offset in ((dl,0),(dr,len(names_p))):
                    k = sum(d)
                    if not k:
                        continue
                    positive = sum(num for v,num in enumerate(d) if bits[v] == 1)
                    a = F(positive,k)
                    mean = 2*a-1
                    mode = comb(k,positive)*a**positive*(1-a)**(k-positive)
                    expected *= prod(1+t*mean*(-1)**(h >> j & 1)
                                     for j in range(offset,offset+k))/mode
                assert direct <= expected and width == sum(dl)+sum(dr)
                cases += 1
            records += len(table)
    assert joint > 0
    return records, cases, joint


def conditional_subsets():
    rows = (3, 5, 6, 7, 8, 9, 10, 12)
    m = len(rows)
    outputs = {sum(parity(x&r) << j for j,r in enumerate(rows)) for x in range(16)}
    dual = [b for b in range(1, 1 << m) if not row_sum(rows,b)]
    multipliers = []
    for k in range(1 << m):
        image = {v&k for v in outputs}
        multipliers.append(((1 << k.bit_count())//len(image),image))
    comparisons = 0
    for t,high,h in product((F(1, 4),F(1, 3)), (F(1, 2),F(3, 5)), (0, 53, 142, 255)):
        for group in (15, 240):
            at_high = tail = 0
            for k, (mult, image) in enumerate(multipliers):
                if h&k not in image:
                    continue
                j = (k&group).bit_count()
                other = k.bit_count()-j
                base = t**other*(1-t)**(4-other)*mult
                at_high += base*high**j*(1-high)**(4-j)
                if j >= 3:
                    tail += base*t**j*(1-t)**(4-j)
            assert tail <= at_high*(t/high)**3*(1-t)/(1-high)
            comparisons += len(multipliers)
    # Condition both selected counts and enlarge to three of four in each group.
    # The expected number of retained nonzero dependencies is bounded after thinning.
    thinnings = 0
    for thick in range(1 << m):
        if (thick&15).bit_count()!=3 or (thick&240).bit_count()!=3:
            continue
        available = [b for b in dual if b&thick == b]
        for kp,km in product(range(3), repeat=2):
            possible = [k for k in range(1 << m) if k&thick == k and
                        (k&15).bit_count()==kp and (k&240).bit_count()==km]
            excess = F(sum(multipliers[k][0]-1 for k in possible), len(possible))
            bound = sum(F(max(kp,km),3)**b.bit_count() for b in available)
            assert excess <= bound
            thinnings += len(possible)
    compatible = 0
    for q in (F(1, 8), F(1, 1025)):
        for k, (factor, image) in enumerate(multipliers):
            d = factor.bit_length()-1
            for h in (0, 53, 142, 255):
                counts = Counter(e.bit_count() for e in range(1 << m) if (e^h)&k in image)
                prob = sum(count*q**j*(1-q)**(m-j) for j,count in counts.items())
                assert prob <= (1-q)**d
                compatible += 1
    return comparisons, thinnings, compatible


if __name__ == "__main__":
    print("Aligned shell, degree gradient and large group count log factor", price_constants())
    print("Residual assignments, mean bounds and two-sided product exposures", exposed_matchings())
    print("Retuned counts, fixed-count thinnings and noisy compatibility tests", conditional_subsets())
    for kind in (False,True):
        print("Last two noisy affine draws and the next exact Gibbs draw", native_outputs(
            kind, (2776,2777,2778), last_affine=LAST_NOISY_HOT_CELL, seed=166282))
