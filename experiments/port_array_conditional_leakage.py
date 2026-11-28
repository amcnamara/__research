"""Rational leakage controls for the four raw groups C1,P1,C2,P2."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


PORTS = (1, 3)
GROUPS = range(4)
EXTERIORS = tuple(f for k in (1, 2, 3) for f in combinations(GROUPS, k)
                  if any(p in f for p in PORTS))
WORDS = tuple(product(range(4), repeat=4))  # Two bits per group, with low weight at most one.


def numerical_certificate():
    assert len(EXTERIORS) == 11 and len(set(EXTERIORS)) == 11
    assert F(4*101, 100)*(1+F(1, 100*8**2)) < F(41, 10)
    assert F(41, 10)**4 < 2**9
    assert 96 / F(1, 32*7) == 21504
    assert F(21504, 200)-28*F(9, 4) > 44
    assert F(1, 8)-4*F(3, 100) == F(1, 8)-2*F(3, 50) == F(1, 200)
    # sqrt(26m)+1 <= sqrt(28m) follows by squaring twice for m>=27.
    assert 2*27-1 > 0 and (2*27-1)**2 > 104*27
    assert 8*27-108 > 0  # derivative of (2m-1)^2-104m
    for m in range(1, 3001):
        for cap, charged in ((3*m//100, 4), (3*m//50, 2)):
            assert 200*(cap+1) >= m and 200*(m-8*charged*cap) >= 8*m
        if m >= 27:
            assert (isqrt(26*m-1)+1)**2 <= 28*m


def port_test():
    # Three nonempty signed tests, one of width three and two of width two.
    clauses = ((1, 2, 3), (1, -3), (2, 3))
    copies = [abs(lit)-1 for clause in clauses for lit in clause]
    m, count = len(clauses), len(copies)
    losses = []
    for p in range(1 << count):
        offset = 0
        failed = 0
        for clause in clauses:
            failed += not any(((p >> (offset+j)) & 1) != (lit < 0)
                              for j, lit in enumerate(clause))
            offset += len(clause)
        losses.append(failed)
        for center in range(8):
            disagreements = sum(((p >> j) ^ (center >> c)) & 1
                                for j, c in enumerate(copies))
            assert failed+disagreements >= losses[0]-p.bit_count()
    assert 8*losses[0] >= m and min(losses) == 0
    return (1 << count)*8


def low(word, groups):
    return all(word[i] != 3 for i in groups)


def amplitudes(fixture):
    values = []
    for word in WORDS:
        high = tuple(i for i in GROUPS if word[i] == 3)
        # Favor all-low and all-high. Distinct positive weights break within-fiber ties.
        factor = (2+len(high)+(word[0] == word[1])) if fixture else 1+sum(i+1 for i in high)
        values.append(factor*(4096 if len(high) in (0, 4) else 1))
    return values


def fibers(exterior):
    result = defaultdict(list)
    for i, word in enumerate(WORDS):
        result[tuple(word[j] for j in exterior)].append(i)
    return tuple(result.values())


def check_reflection(amplitude, exterior, watched):
    maximum = F(0)
    tested = 0
    for fiber in fibers(exterior):
        inside = [i for i in fiber if low(WORDS[i], watched)]
        outside = [i for i in fiber if not low(WORDS[i], watched)]
        if not inside:
            continue
        norm = sum(amplitude[i]**2 for i in fiber)
        hi = sum(amplitude[i]**2 for i in outside)
        probability = F(hi, norm)
        maximum = max(maximum, probability)
        assert outside
        # The off-diagonal block of norm*(2P-I). Establish rank one by all
        # minors against its first pivot, then compare its squared Frobenius norm.
        block = [[2*amplitude[i]*amplitude[j] for j in inside] for i in outside]
        assert all(row[j]*block[0][0] == row[0]*block[0][j]
                   for row in block for j in range(len(inside)))
        assert F(sum(v*v for row in block for v in row), norm**2) == 4*probability*(1-probability)
        for i in fiber:
            assert sum((2*amplitude[i]*amplitude[j]-norm*(i == j))*amplitude[j]
                       for j in fiber) == norm*amplitude[i]
        tested += 1
    return maximum, tested


def run_schedule(amplitude, schedule, watched, bounds):
    start = (3, 0, 3, 0) if tuple(watched) == PORTS else (0, 0, 0, 0)
    start_index = WORDS.index(start)
    psi = [F(i == start_index) for i in range(len(WORDS))]
    prob = psi.copy()
    largest = F(0)
    outside = [i for i, word in enumerate(WORDS) if not low(word, watched)]
    for step, exterior in enumerate(schedule, 1):
        largest = max(largest, bounds[exterior])
        for i, word in enumerate(WORDS):
            if (word[0]*word[3]+i+step) % 3 == 1:
                psi[i] = -psi[i]
        for fiber in fibers(exterior):
            norm = sum(amplitude[i]**2 for i in fiber)
            dot = sum(psi[i]*amplitude[i] for i in fiber)
            mass = sum(prob[i] for i in fiber)
            for i in fiber:
                psi[i] = 2*amplitude[i]*dot/norm - psi[i]
                prob[i] = mass*amplitude[i]**2/norm
        assert sum(prob) == sum(a*a for a in psi) == 1
        assert sum(prob[i] for i in outside) <= step*largest
        assert sum(psi[i]**2 for i in outside) <= 4*step**2*largest
        assert 4*step**2*largest < 1
    return len(schedule)


if __name__ == "__main__":
    numerical_certificate()
    fibers_tested = steps = 0
    for fixture in (0, 1):
        amplitude = amplitudes(fixture)
        for watched, exteriors in ((GROUPS, EXTERIORS), (PORTS, ((1,), (3,)))):
            bounds = {}
            for exterior in exteriors:
                bounds[exterior], n = check_reflection(amplitude, exterior, watched)
                fibers_tested += n
            for start in range(0, len(exteriors), 3):
                schedule = [exteriors[(start+j) % len(exteriors)] for j in range(4)]
                steps += run_schedule(amplitude, schedule, watched, bounds)
    print(f"Checked {len(EXTERIORS)} exterior choices, {port_test():,} native losses, "
          f"{fibers_tested} exact reflection fibers and {steps} scheduled heat-bath/reflection steps.")
    print("Verified both floor thresholds for 3,000 sizes and the uniform 2^(1-44m) certificate.")
