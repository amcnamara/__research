"""Rational rank, reversibility and original native-score bounds for consecutive updates."""

from fractions import Fraction as F
from itertools import product
from math import comb

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_signed_closure_on_the_actual_regular_socket_lift import reduced_log
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE

NAMES = 2**32
A = 1-PENALTY
P_PER_N = F(DEGREE, 60)
PIVOTS_SEEN = F(7, 10000)
SOCKETS_SEEN = F(5, 100000)
CYCLIC_SLACK = F(1, 10**7)


def entropy(z):
    return -z*reduced_log(z)[0]-(1-z)*reduced_log(1-z)[0]


def rank_prices():
    assert 16*A < PIVOTS_SEEN and 16*A*F(1001, 15000) < SOCKETS_SEEN
    assert F(120, DEGREE)*F(120, 100) < A
    # Two signed homogeneous columns for any fixed candidate, after prior exposure.
    denom_error = 2*PIVOTS_SEEN+8*SOCKETS_SEEN+F(12, NAMES)+CYCLIC_SLACK
    numerator_error = 2*PIVOTS_SEEN+16*SOCKETS_SEEN+F(24, NAMES)+2*CYCLIC_SLACK
    bias = F(4, 100)
    below = 1-bias**4-denom_error
    assert F(12, 10)*below > F(1195, 1000)
    # |u|+|v|<=1+bias and max(|u|,|v|)<=1.
    additive = ((1+bias**4)*(1/below-1)+numerator_error/below)/2
    assert additive < F(22, 10000)
    clean_below = 1+F(94, 100)**4-denom_error
    assert F(12, 10)*clean_below > F(21, 10)
    high = F(-1)
    high_near = F(-1)
    for i in range(300, 5000):
        left, right = F(i, 10000), F(i+1, 10000)
        u = 1-2*left
        v = min(u, 2*right+bias)
        q = min(F(1), (1+u**4+v**4)/2+F(22, 10000))
        high = max(high, entropy(right)+F(1195, 1000)*reduced_log(q)[1])
        if left >= F(65, 1000):
            v_near = min(1, u+F(6, 100))
            q_near = min(F(1), (1+(u**4+v_near**4+numerator_error)/clean_below)/2)
            high_near = max(high_near, entropy(right)+F(21, 10)*reduced_log(q_near)[1])
    assert high < -F(1, 2000) and high_near < -F(4, 100)
    return tuple(map(float, (additive, high, high_near)))


def native_prices():
    mean = [F(0)]*31
    second = mean.copy()
    # The polynomial for Pr(Bin(15,1/4+z)>=k); multiply at +z and -z.
    for k in range(1, 16):
        tail = [sum((-1)**(i-k)*comb(15, i)*comb(i-1, k-1)*comb(i, j)*F(1, 4)**(i-j)
                    for i in range(max(k, j), 16)) for j in range(16)]
        for j, a in enumerate(tail):
            for i, b in enumerate(tail):
                mean[i+j] += (-1)**j*a*b
                second[i+j] += (2*k-1)*(-1)**j*a*b
    assert all(v == 0 for v in mean[1::2]+second[1::2])
    centered = [v-2*mean[0]*w for v, w in zip(second, mean)]
    centered[0] += mean[0]**2
    d = F(1201, 10000)**2/4
    price = F(comb(60, 2), NAMES)+F(1, 2**56)
    low = mean[0]-sum(abs(v)*d**j for j, v in enumerate(mean[1:], 1))-15*price
    var = centered[0]+sum(abs(v)*d**j for j, v in enumerate(centered[1:], 1))+225*price
    slack = low-F(45, 16)-F(1, 10000)
    exponent = P_PER_N*slack**2/(2*var+10*slack)
    assert exponent > F(217, 1000)
    return tuple(map(float, (low-F(45, 16), var, exponent)))


def stationary_prices():
    beta = A/(1-A)  # upper bound on -log(1-a)
    start = F(1, 100000)
    annulus_excess = P_PER_N*((beta-A)/2+beta*start+A*(F(12, NAMES)+CYCLIC_SLACK))
    assert A*P_PER_N*F(12, 100)**2/2 < F(2, 100)
    annulus_rate = (F(1, 2)-F(2, 100))*F(4, 100)**2-annulus_excess
    assert annulus_rate > F(65, 100000)
    assert F(12, NAMES)+CYCLIC_SLACK < F(2, 10**7)
    lower_weight = (1-F(12, 100)**4)/2-F(2, 10**7)-F(3, 1000)
    assert lower_weight > F(4965, 10000)
    assert 2*F(3, 1000)**2*P_PER_N > reduced_log(F(2))[1]
    rare_pass = F(19, 100)-beta*P_PER_N*(F(1, 2)+start-F(4965, 10000))
    after_union = rare_pass-entropy(F(3, 100))
    assert rare_pass > F(18, 100) and after_union > F(4, 100)
    return tuple(map(float, (annulus_rate, rare_pass, after_union)))


def exact_two_steps():
    rows = ((15, 0), (15, 1), (51, 0), (60, 0), (39, 1))
    states = range(64)
    good = [{i for i, (r, t) in enumerate(rows) if (r & x).bit_count() % 2 == t} for x in states]
    weight = [F(2, 3)**(len(rows)-len(g)) for g in good]
    transition = []
    for eligible in good:
        table = [F(0)]*64
        for use in product(range(2), repeat=len(eligible)):
            kept = {i for i, on in zip(sorted(eligible), use) if on}
            aff = [j for j in states if kept <= good[j]]
            p = F(1, 3)**len(kept)*F(2, 3)**(len(eligible)-len(kept))
            for j in aff:
                table[j] += p/len(aff)
        assert sum(table) == 1
        transition.append(table)
    for i, row in enumerate(transition):
        for j, p in enumerate(row):
            assert weight[i]*p == weight[j]*transition[j][i]
    # The first word is fair. At the second sweep test every newly satisfied row.
    newly_opened = sum(p*(1-F(2, 3)**len(good[j]-good[i]))/64
                       for i, row in enumerate(transition) for j, p in enumerate(row))
    first = [sum(row[j] for row in transition)/64 for j in states]
    second = [sum(p*row[j] for p, row in zip(first, transition)) for j in states]
    assert sum(first) == sum(second) == 1 and first != second
    assert newly_opened == F(145, 486)
    return len(states)**2, newly_opened


def new_row_prices():
    # Enumerate all four iid endpoint-pair draws at unequal old and new biases.
    inputs = 0
    for counts in product(range(4), repeat=4):
        total = sum(counts)
        if not total:
            continue
        old = F(counts[0]+counts[2]-counts[1]-counts[3], total)
        new = F(counts[0]+counts[1]-counts[2]-counts[3], total)
        signed_overlap = F(counts[0]+counts[3]-counts[1]-counts[2], total)
        for target in range(2):
            numerator = 0
            for a,b,c,d in product(range(4), repeat=4):
                parity = a ^ b ^ c ^ d
                if (parity & 1) != target and (parity >> 1) == target:
                    numerator += counts[a]*counts[b]*counts[c]*counts[d]
            sign = (-1)**target
            assert 4*F(numerator, total**4) == 1-sign*old**4+sign*new**4-signed_overlap**4
            inputs += 1
    t = F(35, 10000)
    assert 2*t**2*P_PER_N > 2*reduced_log(F(2))[1]
    error = F(36, 10000)
    planted = (1-F(1, 10000)**4+F(94, 100)**4-F(601, 10000)**4)/4-error
    failed = (1+F(601, 10000)**4-F(94, 100)**4)/4+error
    assert A*P_PER_N*planted > F(106, 100) and A*P_PER_N*failed < F(145, 1000)
    return inputs, float(planted), float(failed)


def count_tilt():
    # Independent nonidentical (eligible, eligible-and-homogeneous) probabilities.
    count = 0
    for pairs in product(((F(1, 2), F(1, 4)), (F(3, 4), F(1, 8)), (F(1), F(3, 4))), repeat=4):
        a = sum(x for x, _ in pairs)
        b = sum(y for _, y in pairs)
        lam = F(2, 5)
        tilt = a/b
        generating = F(1)
        for x, y in pairs:
            generating *= 1-lam*x+lam*y*tilt
        assert generating <= 1
        for k in range(5):
            good = F(0)
            for flags in product(range(2), repeat=4):
                if sum(flags) >= k:
                    mass = F(1)
                    for flag, (x, y) in zip(flags, pairs):
                        mass *= lam*y if flag else 1-lam*x
                    good += mass
            assert good <= (b/a)**k
            count += 1
    return count


if __name__ == '__main__':
    print('Conditional ratio error, fair shell and planted shell', rank_prices(), flush=True)
    print('Native margin, centered second moment and joint counting exponent', native_prices(), flush=True)
    print('Annulus, central passage and complete-fiber exponents', stationary_prices(), flush=True)
    print('Exact reversible updates, new openings and global count tilts', exact_two_steps(), count_tilt())
    print('Literal two-word flip law and the two first-sector prices', new_row_prices())
