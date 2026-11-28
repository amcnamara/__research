"""The exact clock of a neutral six-occurrence dummy and the honest sparse-core comparison."""

from fractions import Fraction as F
from functools import cache
from math import factorial


ALT = 42


def dummy_marks(word):
    """Uniformize at rate three, including every registered pad hold."""
    outcomes = []
    for i in range(6):
        j = (i+1) % 6
        if word >> i & 1 and not word >> j & 1:
            outcomes.extend(((word ^ (1 << i), 1), (word ^ (1 << j), 1), (word, 1)))
    return tuple(outcomes + [(word, 0)] * (9-len(outcomes)))


MARKS = tuple(dummy_marks(w) for w in range(64))
DESC = tuple(sum(registered for _, registered in row)//3 for row in MARKS)
SLOPE = tuple(sum(DESC[x]-DESC[y] for y, _ in row) for x, row in enumerate(MARKS))


@cache
def poisson_atoms(steps):
    """Integer numerators after each virtual tick. Keep the first two count moments."""
    mass, first, second = ([0]*64 for _ in range(3))
    mass[ALT] = 1
    result = []
    for j in range(steps+1):
        result.append((sum(c*m for c, m in zip(DESC, mass)),
                       sum(x.bit_count()*(6-x.bit_count())*m for x, m in enumerate(mass)),
                       sum(c*c*m for c, m in zip(DESC, mass)),
                       sum(SLOPE[x]*mass[x] for x in range(64)),
                       sum(first), sum(second), sum(c*m for c, m in zip(DESC, first))))
        if j == steps:
            break
        nm, nf, ns = ([0]*64 for _ in range(3))
        for x, options in enumerate(MARKS):
            for y, registered in options:
                nm[y] += mass[x]
                nf[y] += first[x] + registered*mass[x]
                ns[y] += second[x] + registered*(2*first[x]+mass[x])
        mass, first, second = nm, nf, ns
    return result


def curve(t, steps=128):
    """Outward rational enclosures for loss, area, loss², -h', count, count², loss*count."""
    t = F(t)
    rate = 3*t
    if t < 0 or steps < rate+2:
        raise ValueError("use nonnegative time and at least three ticks past the Poisson mean")
    def exp_tail(cutoff):
        first = rate**(cutoff+1) / factorial(cutoff+1)
        return first/(1-rate/(cutoff+2))
    tail = exp_tail(steps)
    tail_j = rate*exp_tail(steps-1)
    tail_jj = rate**2*exp_tail(steps-2)+tail_j
    denom, weight, weighted = F(0), F(1), [F(0)]*7
    nine = 1
    for j, atoms in enumerate(poisson_atoms(steps)):
        denom += weight
        for i, a in enumerate(atoms):
            weighted[i] += weight*a/nine
        weight *= rate/(j+1)
        nine *= 9
    max_tails = (3*tail, 9*tail, 9*tail, 6*tail, tail_j, tail_jj, 3*tail_j)
    pairs = [(a/(denom+tail), (a+b)/denom) for a, b in zip(weighted, max_tails)]
    # SLOPE counts the sum of the losses at three times the actual clock rates.
    pairs[3] = tuple(v/3 for v in pairs[3])
    low, high = pairs[1]
    pairs[1] = (F(3, 2)*(9-high), F(3, 2)*(9-low))
    return pairs


def half_crossing(bits=15):
    lo, hi = F(7), F(8)
    for _ in range(bits):
        mid = (lo+hi)/2
        a, b = curve(mid)[0]
        if a > F(1, 2):
            lo = mid
        elif b < F(1, 2):
            hi = mid
        else:
            raise ArithmeticError("increase the enclosure precision for this midpoint")
    return lo, hi


def neutral_polynomial():
    """Check the seventh-order rational transform on all 64 literal dummy states."""
    coefficients = (336, 1928, 3060, 2258, 894, 195, 22, 1)
    values = list(DESC)
    powers = []
    for _ in coefficients:
        powers.append(values)
        values = [sum(values[y]-values[x] for y, _ in row) for x, row in enumerate(MARKS)]
    if any(sum(c*v[x] for c, v in zip(coefficients, powers)) for x in range(64)):
        raise ArithmeticError("wrong generator annihilator")
    numerator = tuple(sum(coefficients[j]*powers[j-i-1][ALT] for j in range(i+1, 8))
                      for i in range(7))
    return numerator, coefficients
