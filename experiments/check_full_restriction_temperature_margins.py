"""Exact endpoint certificates, common-temperature quadrature and equal observed-label laws."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, log, prod
from random import Random

from included_rows_at_one_common_sat_temperature import GRID_SIZE, grid_weight, included_row_trial
from synthesizing_pauli_clause_updates import parity


def log_interval(x):
    """Rational upper and lower bounds for log(x) with x >= 1."""
    z = (x-1)/(x+1)
    assert 0 <= z < 1
    partial = 2*sum(z**(2*i+1)/(2*i+1) for i in range(20))
    return partial, partial + 2*z**41/(41*(1-z*z))


def constants():
    ln2_lo, ln2_hi = log_interval(F(2))
    w, p, skip = F(1, 256), F(5035, 10000), F(1, 10**9)
    result = []
    for q, tolerance, threshold in ((F(0), F(12, 10000), F(12162, 100000)),
                                     (F(1, 1025), F(7, 10000), F(1221, 10000))):
        hit = q+(1-2*q)*p
        no = log_interval(1/(hit+(1-hit)*w))[0]/(8*ln2_hi)-skip
        yes = F(25, 208)+q+F(30, 2**50)+skip/2
        allowance = tolerance+F(1, 2*GRID_SIZE)
        assert yes+allowance < threshold < no-allowance
        result.append((float(yes), float(no)))
    near = F(25, 208)/F(9999, 10000)+F(1, 10**6)+F(1, 1025)
    far = log_interval(2/(1+w))[0]/(8*ln2_hi)
    assert far-near > F(311, 100000)
    assert (far-near-F(1, GRID_SIZE))/2 > F(143, 100000)
    # H(1/250) = log(250)/250 + (249/250) log(250/249).
    log250_hi = 8*ln2_hi - log_interval(F(256, 250))[0]
    entropy_hi = (log250_hi+249*log_interval(F(250, 249))[1])/250
    assert (1-F(25, 26)/F(9999, 10000))*ln2_lo > entropy_hi
    return result, float(far-near)


def actual_quadrature():
    rows, h = (1, 2, 3, 4, 5, 7), 0b110000
    losses = [[parity(mask & x) ^ ((h >> i) & 1) for i, mask in enumerate(rows)] for x in range(8)]
    counts = list(map(sum, losses))
    true = -log(sum(256.0**(-v) for v in counts)/8)/(len(rows)*log(256))
    totals = []
    for i in range(GRID_SIZE):
        w = float(grid_weight(i))
        mass = [w**v for v in counts]
        totals.append(sum(a*b for a, b in zip(mass, counts, strict=True))/(len(rows)*sum(mass)))
    assert all(a >= b for a, b in zip(totals, totals[1:]))
    assert abs(sum(totals)/GRID_SIZE-true) <= 1/(2*GRID_SIZE)
    inputs = []
    def capture(records, address, weight):
        assert all(sign in (0, 1) for _, sign in records)
        assert len(records) == 5 and 0 <= address < 5 and F(1, 256) <= weight <= 1
        inputs.append(records[address])
        return F(1, 4)
    rng = Random(395621)
    for _ in range(20):
        assert included_row_trial(rows, h, 4, rng, capture, F(1, 5)) == F(1, 4)
    return true, sum(totals)/GRID_SIZE, len(inputs)


def finite_laws():
    rows = (1, 2, 4, 8, 16, 31, 7)
    m, n = len(rows), 5
    code = [sum(parity(row & x) << i for i, row in enumerate(rows)) for x in range(1 << n)]
    dual = [s for s in range(1, 1 << m) if all(not parity(s & y) for y in code)]
    distance = min(s.bit_count() for s in dual)
    q = F(1, 8)
    noise = [q**y.bit_count()*(1-q)**(m-y.bit_count()) for y in range(1 << m)]
    near = [sum(noise[y^v] for v in code)/len(code) for y in range(1 << m)]
    assert sum(near) == 1
    count = 0
    for k in range(distance):
        for members in combinations(range(m), k):
            mask = sum(1 << i for i in members)
            histogram = {}
            for y, prob in enumerate(near):
                seen = y & mask
                histogram[seen] = histogram.get(seen, 0)+prob
            assert set(histogram.values()) == {F(1, 2**k)}
            count += 1
    w = F(1, 256)
    energies = [-log(float(sum(w**(y^v).bit_count() for v in code)/len(code)))/(m*log(256))
                for y in range(1 << m)]
    near_mean = sum(float(p)*a for p,a in zip(near, energies, strict=True))
    far_mean = sum(energies)/(1 << m)
    assert near_mean < far_mean
    return distance, count, near_mean, far_mean


def without_replacement():
    tests = 0
    for size in range(3, 10):
        for good in range(size+1):
            for k in range(1, size):
                a, b = F(3, 128), F(27, 32)
                weights = [b]*good+[a]*(size-good)
                mean = sum(prod(t) for t in combinations(weights, k))/comb(size, k)
                assert mean <= (sum(weights)/size)**k
                tests += 1
    return tests


if __name__ == "__main__":
    print("Certified genuine YES upper and NO lower bounds, fixed-scope noisy gap", constants(), flush=True)
    print("Common-temperature integral, full dyadic sweep, callback trials", actual_quadrature(), flush=True)
    print("Distance, exactly uniform subsets, near and far integrated loss", finite_laws(), flush=True)
    print("Finite-population product bounds", without_replacement(), flush=True)
