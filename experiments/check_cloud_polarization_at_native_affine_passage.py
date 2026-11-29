"""Check the genuine folded-source polarization costs and noise around its honest exterior."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_interpolation_on_oppositely_marked_folded_socket_lifts import common_types
from check_noisy_typed_sweep_and_numbered_scores import scored_private
from check_signed_closure_on_the_actual_regular_socket_lift import reduced_log
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, fair_loss_mass


def constants():
    a = 1-PENALTY
    beta = a/(1-a)
    per_bit = F(DEGREE, 60)
    start_error = F(1, 10**7)
    s = F(4, 10000)
    rounding = F(1, 10**6)
    warm_excess = per_bit*((beta-a)/2+beta*start_error)
    exponent = (F(1, 2)-a*per_bit*(1+rounding)/8)*s-warm_excess
    assert exponent > F(28, 10**6)
    fair = fair_loss_mass(15)
    mu = sum(j*p for j,p in enumerate(fair))
    variance = sum((j-mu)**2*p for j,p in enumerate(fair))
    margin = mu-F(45, 16)-F(15, 2)*s-15*rounding-F(1, 10000)
    centered = variance+26*F(15, 2)*s+225*rounding
    rate = per_bit*margin**2/(2*centered+10*margin)
    assert rate > F(37, 1000)
    assert 2*F(3, 1000)**2*per_bit > reduced_log(F(2))[1]
    floor = (1-(1+rounding)*s)/2-F(3, 1000)
    assert floor > F(4967, 10000)
    low_s_rate = F(25, 1000)-beta*per_bit*(F(1, 2)+start_error-floor)
    assert low_s_rate > F(16, 1000)
    tail = (F(1, 4)-F(4, 10)**2)*s/(1-F(4, 10)**2)
    assert tail > F(42, 10**6)
    return tuple(map(float, (exponent, margin, centered, rate, low_s_rate, tail)))


def activation_count(probabilities):
    law = [F(1)]
    for p in probabilities:
        new = [F(0)]*(len(law)+1)
        for i, mass in enumerate(law):
            new[i] += (1-p)*mass
            new[i+1] += p*mass
        law = new
    return law


def independent_cost(first, second):
    left = activation_count(first)
    right = activation_count(second)
    return sum(min(i,j)*x*y for i,x in enumerate(left) for j,y in enumerate(right))


def folded_reversals():
    inspected = 0
    for v,w in product(range(-4,5), repeat=2):
        u,t = F(v,4),F(w,4)
        for first_sign,second_sign in product(range(2), repeat=2):
            loss = F(0)
            for a,b,reverse in product(range(2), repeat=3):
                probability = (1+(-1)**a*u)*(1+(-1)**b*t)/8
                loss += probability*(a ^ first_sign ^ reverse == 0 and b ^ second_sign ^ reverse == 0)
            assert loss == (1+(-1)**(first_sign+second_sign)*u*t)/4
            assert abs(loss-F(1,4)) <= (u**2+t**2)/8
            inspected += 1
    fourth = 0
    for vals in product([F(j, 4) for j in range(-4,5)], repeat=4):
        assert abs(prod(vals)) <= sum(b**4 for b in vals)/4
        fourth += 1
    return inspected, fourth


def literal_two_by_two():
    # Compare all reversals and all literal noise outcomes on two rows per signed bank.
    flips = F(2,5)
    tested = 0
    for pairs in (((0,1),(1,0),(1,1),(0,0)), ((0,1),(1,0),(0,1),(1,1))):
        joint = 0
        weight = 0
        for rev in product(range(2),repeat=4):
            base = [v ^ r for pair,r in zip(pairs, rev) for v in pair]
            for mask in range(256):
                mass = 2**mask.bit_count()*3**(8-mask.bit_count())
                bits = [v^(mask>>k & 1) for k,v in enumerate(base)]
                fails = [bits[j] == bits[j+1] == 0 for j in range(0,8,2)]
                joint += mass*min(sum(fails[:2]), sum(fails[2:]))
                weight += mass
                tested += 1
        assert weight == 16*5**8
        p = flips*(1-flips)
        q = ((1-flips)**2+flips**2)/2
        ps = [q if a == b else p for a,b in pairs]
        assert F(joint,weight) == independent_cost(ps[:2], ps[2:])
    return tested


def honest_full_stars():
    frames, _ = common_types()
    tables = (0,2,4,10)
    rng = Random(71598)
    p,q = F(6,25),F(13,50)
    values = [independent_cost([p]*15, [q]*equal+[p]*(15-equal)) for equal in range(16)]
    assert values == sorted(values) and values[-1]+F(15,10**6) < F(281,100)
    assert (1-F(1,5)**4)/2 > F(499,1000)
    checks = private = 0
    for frame in frames:
        names = list(map(abs, frame))
        assert len(set(names)) == 60
        for a,b in product(range(1,8), repeat=2):
            cell = (a&1)+2*(b&1)
            pivot = int(cell in (1,2))
            honest = [(tables[(v-1)//64]>>cell) & 1 for v in names]
            signs = [int(v<0) for v in frame]
            truths = [x ^ s for x,s in zip(honest, signs)]
            equal = [truths[j] == truths[j+1] for j in range(0,60,2)]
            active = equal[15:] if pivot else equal[:15]
            inactive = equal[:15] if pivot else equal[15:]
            assert not any(active) and values[sum(inactive)] <= values[-1]
            for j in range(0,60,2):
                r = rng.getrandbits(1)
                signs[j] ^= r
                signs[j+1] ^= r
            noisy = [x ^ sign ^ int(rng.randrange(5) < 2) for x,sign in zip(honest, signs)]
            private += scored_private([(checks,names,signs,noisy)])
            checks += 1
    return checks, private, float(values[-1]), float(F(45,16)-values[-1])


if __name__ == '__main__':
    print('Profile cost, native margin/variance/rate, low-S rate, strong-cloud mass', constants(), flush=True)
    print('Signed pair laws, four-site bounds and literal joint rows', folded_reversals(), literal_two_by_two(),
          flush=True)
    print('Honest folded stars, numbered clauses, exact worst mean and pass margin', honest_full_stars())
