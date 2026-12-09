"""Independent local charge, bank concavity and sparse-binomial price controls."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod


CUTOFF = Fraction(3, 32)
ETA = Fraction(1, 2**25)
HIGH_ERROR = 55*ETA
LOW_ERROR = HIGH_ERROR + ETA**2/(4*(1-ETA))
GRID = 1 << 82
NAMES = 3402


@cache
def bank_coefficients():
    """Multiply binomial survival polynomials, using min(X,Y) = sum of joint tails."""
    mass = []
    for k in range(16):
        coeff = [0]*16
        for i in range(k+1):
            for j in range(16-k):
                coeff[i+j] += (comb(15,k)*comb(k,i)*comb(15-k,j)
                               * 3**(15-k-j)*(-1)**j)
        mass.append(coeff)
    total = [0]*31
    for threshold in range(1, 16):
        tail = [sum(row[j] for row in mass[threshold:]) for j in range(16)]
        for i, a in enumerate(tail):
            for j, b in enumerate(tail):
                total[i+j] += a*b*(-1)**j
    assert not any(total[1::2])
    return tuple(Fraction(c, 30*4**30) for c in total[::2])


def direct_bank(b):
    p, q = (1+b)/4, (1-b)/4
    def dist(p):
        return [comb(15,k)*p**k*(1-p)**(15-k) for k in range(16)]
    return sum(min(i,j)*a*c for i,a in enumerate(dist(p))
               for j,c in enumerate(dist(q)))/30


def local_charges():
    # Each tuple is rare, first majority and second majority in the decoded exterior gauge.
    legal = [(r,b,c) for r,b,c in product(range(2),repeat=3) if not r or not (b or c)]
    rows = [(2*i, 2*i+1, 2*((i+1)%3)) for i in range(3)]
    rows.append((1,3,5))
    minima = {}
    trials = 0
    for cores in product(legal,repeat=3):
        selected = sum(t[0] for t in cores)
        bits = [bit for t in cores for bit in t[1:]]
        failed = [row for row in rows if not any(bits[i] for i in row)]
        # One changed occurrence per failed row is enough for a minimum since W is increasing.
        for hits in product(*failed):
            w = sum((0,8,12)[hits.count(i)] for i in range(6))
            assert w >= 8*max(0,selected-1)
            if selected == 3:
                assert len(failed) == 4 and w >= 24
            minima[selected] = min(minima.get(selected,w),w)
            trials += 1
    assert minima == {0:0,1:0,2:8,3:24}
    return trials, minima


def exponential_bracket(x):
    # Positive Taylor terms bracket exp(x); bound the remainder geometrically.
    n = 60
    partial = sum(x**j/factorial(j) for j in range(n+1))
    next_term = x**(n+1)/factorial(n+1)
    return partial, partial+next_term/(1-x/(n+2))


def universal_threshold():
    coeff = bank_coefficients()
    for i in range(-15,16):
        b = Fraction(i,15)
        assert direct_bank(b) == sum(c*b**(2*j) for j,c in enumerate(coeff))
    h, gain = coeff[0], [-c for c in coeff[1:]]
    bernstein = [sum(gain[j]*Fraction(comb(i,j),comb(14,j)) for j in range(i+1))
                 for i in range(15)]
    assert all(a>b for a,b in zip(bernstein,bernstein[1:]))
    assert h == bernstein[-1] == Fraction(27065987806868645, 2**58)
    assert bernstein[0] == Fraction(44814046060476615, 2**58)
    necessary = (h-CUTOFF-LOW_ERROR)/bernstein[0]
    sufficient = (h-CUTOFF+HIGH_ERROR)/h
    assert exponential_bracket(Fraction(8*5260,3*2025))[1] < 1/necessary
    assert exponential_bracket(Fraction(8*5261,3*2025))[0] > 1/necessary
    for weight, verdict in ((16,"pass"),(24,"fail"),(32,"fail")):
        collision = Fraction(2025*42-weight,2025*42)**30000
        assert (collision > sufficient if verdict == "pass" else collision < necessary)
    return float(necessary), float(sufficient)


@cache
def split_costs(minority, depth=80):
    """Dyadic bounds for the expected bank minimum after k nontrivial projections."""
    positive, other = 5-minority, minority
    coeff = bank_coefficients()
    common_den = 30*4**30
    factors = [int(c*common_den) for c in coeff]
    moments = [1]*16  # Numerators at denominator 5**(2*j*k).
    result = []
    for k in range(depth+1):
        denominator = common_den*5**(30*k)
        numerator = sum(c*m*5**((30-2*j)*k)
                        for j,(c,m) in enumerate(zip(factors,moments,strict=True)))
        assert 0 <= numerator <= denominator
        lo, rem = divmod(numerator*GRID, denominator)
        result.append((lo,lo+bool(rem)))
        moments = [sum(comb(2*j,2*i)*positive**(2*i)*other**(2*(j-i))*moments[i]*moments[j-i]
                       for i in range(j+1)) for j in range(16)]
    assert all(left[0] <= right[0] for left,right in zip(result,result[1:]))
    return tuple(result)


def bank_interval(repetitions, damaged, minority):
    """Sum positive binomial masses with outward rounding, including the omitted tail."""
    costs = split_costs(minority)
    base = Fraction(NAMES-damaged,NAMES)**repetitions
    lo, rem = divmod(base.numerator*GRID,base.denominator)
    hi = lo+bool(rem)
    mass_low = sum_low = sum_high = 0
    for k,(cost_lo,cost_hi) in enumerate(costs[:repetitions+1]):
        mass_low += lo
        sum_low += lo*cost_lo
        sum_high += hi*cost_hi
        numerator, denominator = (repetitions-k)*damaged, (k+1)*(NAMES-damaged)
        lo = lo*numerator//denominator
        hi = -(-hi*numerator//denominator)
    tail = max(0,GRID-mass_low)
    # All exact costs lie between zero and one; allow any price in that interval for the tail.
    return Fraction(sum_low,GRID**2), Fraction(sum_high+tail*GRID,GRID**2)


def first_true(predicate):
    lo, hi = 30000, 45000
    assert not predicate(lo) and predicate(hi)
    while hi-lo>1:
        mid = (lo+hi)//2
        if predicate(mid):
            hi = mid
        else:
            lo = mid
    return hi


def tagged_splits():
    """Enumerate all three-tag laws on sites with 0, 1 or 2 minority occurrences."""
    totals = {}
    coeff = bank_coefficients()
    @cache
    def price(numerator):
        b = Fraction(numerator,125)
        return sum(c*b**(2*j) for j,c in enumerate(coeff))
    for counts in product(range(3),repeat=3):
        weights = [prod(n if flag else 5-n for n,flag in zip(counts,address,strict=True))
                   for address in product((0,1),repeat=3)]
        assert sum(weights) == 125
        totals[counts] = sum(price(abs(sum(w*s for w,s in zip(weights,signs,strict=True))))
                             for signs in product((-1,1),repeat=8))/256
    edges = 0
    for profile, value in totals.items():
        for j,n in enumerate(profile):
            if n < 2:
                neighbor = profile[:j]+(n+1,)+profile[j+1:]
                assert value < totals[neighbor]
                edges += 1
    return len(totals)*256, edges


def prices():
    # Literal independent fair-sign enumeration through k=2 checks the moment recursion.
    small = 0
    for minority in (1,2):
        for k in range(3):
            weights = [Fraction(prod(minority if bit else 5-minority for bit in address),5**k)
                       for address in product((0,1),repeat=k)]
            vals = [direct_bank(sum(w*s for w,s in zip(weights,signs,strict=True)))
                    for signs in product((-1,1),repeat=len(weights))]
            exact = sum(vals)/len(vals)
            low, high = split_costs(minority)[k]
            assert low <= exact*GRID <= high
            small += len(vals)
    for damaged,minority in ((2,1),(2,2),(4,1)):
        low, high = bank_interval(30000,damaged,minority)
        assert high-low < Fraction(1,10**9)
        if (damaged,minority) == (2,1):
            assert high+HIGH_ERROR < CUTOFF
        else:
            assert low-LOW_ERROR > CUTOFF
        print("30000 repetitions",damaged,minority,float(low-LOW_ERROR),float(high+HIGH_ERROR))
    earliest_uncertain = first_true(lambda u: bank_interval(u,2,1)[1]+HIGH_ERROR >= CUTOFF)
    first_universal_failure = first_true(lambda u: bank_interval(u,2,1)[0]-LOW_ERROR > CUTOFF)
    for u in (earliest_uncertain-1,earliest_uncertain,first_universal_failure-1,first_universal_failure):
        lo, hi = bank_interval(u,2,1)
        print("42-cell optimum",u,float(lo-LOW_ERROR),float(hi+HIGH_ERROR))
    assert (earliest_uncertain-1,first_universal_failure) == (36630,36745)
    return small, earliest_uncertain-1, first_universal_failure


if __name__ == "__main__":
    print("local repairs", local_charges())
    print("necessary and sufficient collision", universal_threshold())
    print("three-tag fair signs and increasing profile steps", tagged_splits())
    print("signed controls; last certified pass and first uniform failure", prices())
