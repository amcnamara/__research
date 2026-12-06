"""Independently price the two banks sharing a folded left question and its dyadic crossing."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial

from optimized_pivot_prices_for_odd_sat_characters import signed_cycle


B = 25
T = 1 << B
GAP = 1810
SPAN = GAP*T
CUTOFF = F(45, 16)
PARENT_PASS = 41_882_900_000
PARENT_FAIL = 41_917_500_000


def binomial_atoms(n, p):
    a, b = p.as_integer_ratio()
    return [comb(n, i)*a**i*(b-a)**(n-i) for i in range(n+1)], b**n


def bank_minimum(p, r, slots=15):
    """Use the absolute difference of the two counts, including all ties."""
    left, den_left = binomial_atoms(slots, p)
    right, den_right = binomial_atoms(slots, r)
    difference = sum(abs(i-j)*first*second for i, first in enumerate(left)
                     for j, second in enumerate(right))
    return (slots*(p+r)-F(difference, den_left*den_right))/2


def price(q):
    return bank_minimum((1-q)/4, (1+q)/4)


def strictly_less(n, p, m, r):
    first, x = binomial_atoms(n, p)
    second, y = binomial_atoms(m, r)
    return F(sum(a*sum(second[i+1:]) for i, a in enumerate(first)), x*y)


def slope(q):
    p, r = (1-q)/4, (1+q)/4
    return F(15, 4)*(strictly_less(14, r, 15, p)-strictly_less(14, p, 15, r))


def kernel_curvature(q):
    total = F()
    for removed, multiplicity in ((0, 15*14), (1, 2*15**2), (2, 15*14)):
        first, x = binomial_atoms(15-removed, (1-q)/4)
        second, y = binomial_atoms(13+removed, (3-q)/4)
        tie = sum(value*second[14-i] for i, value in enumerate(first) if 0 <= 14-i < len(second))
        total += F(multiplicity*tie, x*y)
    return -total/16


def curvature_cap():
    # The maximum point mass of thirteen same-bank survivors, optimized in p on [1/2,3/4].
    bound = F(0)
    for i in range(14):
        p = max(F(1, 2), min(F(i, 13), F(3, 4)))
        bound = max(bound, comb(13, i)*p**i*(1-p)**(13-i))
    assert bound == F(8444007, 33554432)
    return 30*29*bound/16


def log_interval(z, terms=24):
    """Bound log((1+z)/(1-z)) using the odd power series and its geometric tail."""
    lower = 2*sum(z**(2*i+1)/(2*i+1) for i in range(terms))
    upper = lower+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lower, upper


def alpha_interval():
    low_two, high_two = log_interval(F(1, 3))
    low_ratio, high_ratio = log_interval(F(1, 15))
    lower = F(3, 2)-high_ratio/(2*low_two)
    upper = F(3, 2)-low_ratio/(2*high_two)
    lo, hi = F(1403677461028802, 10**15), F(1403677461028803, 10**15)
    assert lo < lower < upper < hi
    return lo, hi


ALPHA_LO, ALPHA_HI = alpha_interval()


def mean_quiet(a, alpha):
    return 1+(B-alpha*a)/SPAN-F(1, 2*T)


def common_price_errors(first=PARENT_PASS, last=PARENT_FAIL):
    """Uniform bound for the full displayed price on the parent's unresolved interval."""
    low = mean_quiet(last, ALPHA_HI)
    high = mean_quiet(first, ALPHA_LO)
    mid = F(1, 32)
    curvature = curvature_cap()
    derivative = abs(slope(mid))+curvature*max(abs(low-mid), abs(high-mid))
    assert derivative < F(1, 2)
    # Clip the ideal continuous count to [0,1]. The rank variance gives its signed bias.
    variance = ALPHA_HI**2*last/SPAN**2
    rounding = (F(1, 2)+F(33, GAP)+F(1, 1 << 30))/T
    mean_error = rounding+variance*(1/low+1/(1-high))/4
    second = F(129, 128)*variance+129*rounding**2
    # Both eligible fiber counts concentrate on half their total, for either folded orientation.
    assert F(first, 5)**12/factorial(12) > (1 << 300)
    eligible_error = F(15, 2*(1 << 58))
    delta, eps = F(1, T), F(1, 1 << 40)
    saved = 36*(15*delta)**12+F(36, 16)*F(3, 35)**12
    print_error = 30*saved+915*(3*eps+5*eps/(1-eps))+15*eps
    upper = derivative*mean_error+eligible_error+print_error
    return upper+curvature*second/2, upper, F(15, 4)*mean_error+eligible_error+print_error


def price_interval(a):
    assert PARENT_PASS <= a <= PARENT_FAIL
    lower_error, upper_error, _ = common_price_errors()
    return price(mean_quiet(a, ALPHA_LO))-lower_error, price(mean_quiet(a, ALPHA_HI))+upper_error


def certified_crossings():
    def first(predicate):
        lo, hi = PARENT_PASS, PARENT_FAIL
        assert not predicate(lo) and predicate(hi)
        while hi-lo > 1:
            m = (lo+hi)//2
            if predicate(m):
                hi = m
            else:
                lo = m
        return hi
    passing = first(lambda n: price_interval(n)[1] >= CUTOFF)-1
    failing = first(lambda n: price_interval(n)[0] > CUTOFF)
    assert price_interval(passing)[1] < CUTOFF <= price_interval(passing+1)[1]
    assert price_interval(failing-1)[0] <= CUTOFF < price_interval(failing)[0]
    return passing, failing, tuple(map(float, common_price_errors()[:2]))


def two_original_prices():
    endpoints = []
    for a in (41_536_700_000, 41_969_400_000):
        lower_error, upper_error, fixed_error = common_price_errors(a, a)
        lo, hi = mean_quiet(a, ALPHA_HI), mean_quiet(a, ALPHA_LO)
        actual = price(hi)-lower_error, price(lo)+upper_error
        pinned_floor = F(15, 4)*(1-hi)-fixed_error
        if a == 41_536_700_000:
            assert actual[1] < F(2809703, 10**6) and pinned_floor > F(359995, 10**5)
        else:
            assert actual[0] > F(2812888, 10**6) and pinned_floor > F(363746, 10**5)
        endpoints.append((a, *map(float, actual), float(pinned_floor)))
    return endpoints


def correlated_left_control():
    # Both folded functions vanish at 00. Their center bits at 01 are opposite.
    costs = []
    for e in (F(0), F(1, 8), F(1, T), F(1, T*T)):
        pairs = []
        for f in (2, 4):
            params = []
            for table in (f, f ^ 15):
                center_bit = (table >> 1) & 1
                prob = F()
                for first, flag in product(range(2), repeat=2):
                    second = first ^ (flag if center_bit else 1)
                    if first == second == 0:
                        prob += (e if flag else 1-e)/2
                params.append(prob)
            assert sorted(params) == [0, (1-e)/2]
            pairs.append(params)
        shared = sum(bank_minimum(p, r) for p, r in pairs)/2
        pooled = bank_minimum(*(sum(column)/2 for column in zip(*pairs)))
        assert shared == 0
        if e <= F(1, T):
            assert pooled > CUTOFF
        costs.append((str(e), float(shared), float(pooled)))
    return costs


def curvature_and_mixture_extremes():
    # Differentiate the generating polynomial for X+15-Y through each Bernoulli convolution.
    for j in range(31):
        q = F(j, 30)
        coefficients = [(F(1), F(0), F(0))]
        for p in [(1-q)/4]*15+[(3-q)/4]*15:
            after = [[F(0), F(0), F(0)] for _ in range(len(coefficients)+1)]
            for i, (a, b, c) in enumerate(coefficients):
                for bit, factor, deriv in ((0, 1-p, F(1, 4)), (1, p, -F(1, 4))):
                    entry = after[i+bit]
                    entry[0] += factor*a
                    entry[1] += factor*b+deriv*a
                    entry[2] += factor*c+2*deriv*b
            coefficients = after
        values = [sum(abs(i-15)*triple[k] for i, triple in enumerate(coefficients))
                  for k in range(3)]
        assert F(15, 4)-values[0]/2 == price(q)
        assert -values[1]/2 == slope(q)
        assert -values[2]/2 == kernel_curvature(q)
        assert -curvature_cap() <= kernel_curvature(q) < 0
    q = F(1, 50)
    # Two families of left-question mixtures with the same (sorted) mean attenuation.
    assert (1-q)*price(F(0))+q*price(F(1)) < CUTOFF < price(q)
    return 31, float((1-q)*price(F(0))), float(price(q))


def two_stage_mixtures():
    """Conditional stars with many-to-one left names and dependent hidden parameters."""
    classes, checks = 0, 0
    for slots in (1, 2, 3):
        for nums in product(range(3), repeat=4):
            # Two raw questions per observed name have complementary attenuations.
            p0, r0, p1, r1 = [F(v, 4) for v in nums]
            p, r = (p0+p1)/2, (r0+r1)/2
            # Fresh hidden question per slot; only the observed left name is shared.
            atoms = {0: F(1)}
            for prob0, prob1, sign in [(p0, p1, 1)]*slots+[(r0, r1, -1)]*slots:
                after = {}
                for start, mass in atoms.items():
                    for prob in (prob0, prob1):
                        after[start] = after.get(start, 0)+mass*(1-prob)/2
                        after[start+sign] = after.get(start+sign, 0)+mass*prob/2
                atoms = after
            result = (slots*(p+r)-sum(abs(d)*a for d, a in atoms.items()))/2
            assert result == bank_minimum(p, r, slots)
            classes += 1
            checks += len(atoms)
    return classes, checks


def signed_row(n, positives, majority, index):
    shift, i = divmod(index, n)
    names = [1+i, 1+n+(i+shift) % n, 1+2*n+(i+2*shift) % n]
    if index < positives:
        return tuple(names)
    if majority:
        return tuple(-v for v in names)
    axis = (0, 0, 1, 1, 2)[shift]
    names[axis] = -names[axis]
    return tuple(names)


def attainable_centers():
    rows, intervals = 0, 0
    for n in (9, 17, 34):
        for mode in ("minority", "majority"):
            for positives in (0, n-1, n+3, 2*n):
                expected = signed_cycle(n, positives, mode)
                assert expected == [signed_row(n, positives, mode == "majority", j)
                                    for j in range(5*n)]
                rows += len(expected)
    # This necessary lower bound does not assert that the least integer it allows is sound.
    assert 13**200 < (1 << 179)*7**200
    assert B+GAP*(74*T//100)-7 > F(179, 200)*50_000_000_000
    for a in (41_536_700_000, 41_969_400_000, 41_905_182_141, 41_905_186_003):
        for u in (50_000_000_001, (5*a+1)//2, 1 << 128):
            for k in (1, 3):
                n, positives = k*u, 5*k*a
                for majority in (False, True):
                    if majority and 5*a > 2*u:
                        continue
                    assert F(u*positives, 5*n) == a
                    positive_count = 0
                    for shift in range(5):
                        stop = max(0, min(n, positives-shift*n))
                        for start, end in ((0, stop), (stop, n)):
                            if start == end:
                                continue
                            for i in {start, end-1}:
                                edge = signed_row(n, positives, majority, shift*n+i)
                                assert all(v > 0 for v in edge) == (i < stop)
                                witness = [abs(v) <= n if majority else True for v in edge]
                                assert any(bit != (v < 0) for bit, v in zip(witness, edge))
                            positive_count += (end-start)*(start < stop)
                            intervals += 1
                    assert positive_count == positives
    return rows, intervals


if __name__ == "__main__":
    print("Questionwise and pooled prices", correlated_left_control())
    print("Exact curvature identities and equal-mean endpoint costs", curvature_and_mixture_extremes())
    print("Conditional mixture tables and signed count bins", two_stage_mixtures())
    print("Literal old rows and large address intervals", attainable_centers())
    print("Original two integer means, optimized intervals and fixed-pivot lower bounds", two_original_prices())
    print("Last certified integer pass, first certified integer failure, uniform error", certified_crossings())
