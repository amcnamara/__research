"""Price a full native split-walk window from the positions of its Q inlet seeds."""

from collections import Counter
from fractions import Fraction as F
from math import factorial

from split_core_transmission_first_visits import fiber_kernel


WIDTH = 6
RATE = 16
GRID = 128
ORDER = 128
SCALE = 1 << 42
STATES = [(word, first, second) for second in range(3) for first in range(3)
          for word in range(1 << WIDTH)]


def inlet_word(model, k, selected, slot, dummy_ones=()):
    """Use the first core at selected Q sites, indexed locally from zero."""
    if slot not in range(4) or any(i not in range(k) for i in selected):
        raise ValueError("invalid Q site or inlet slot")
    clones = [0] * model.clones
    for site in selected:
        fiber = model.fibers[2 * (k + site) + 1]
        clones[fiber[slot] - 1] = 1
    for site in dummy_ones:
        if site not in range(k):
            raise ValueError("invalid P dummy site")
        for v in model.fibers[4*k + 3*site + 3]:
            clones[v - 1] = 1
    return clones


def distance_to_inlet_words(model, k, clones, seeds, slot):
    """Exact Hamming distance, allowing every seed set and every coherent dummy."""
    if len(clones) != model.clones or not 0 <= seeds <= k or slot not in range(4):
        raise ValueError("invalid occurrence word or inlet parameters")
    cost = sum(clones)
    for site in range(k):
        ones = sum(clones[v - 1] for v in model.fibers[4*k + 3*site + 3])
        cost += min(ones, 6 - ones) - ones
    eligible = sum(clones[model.fibers[2*(k + site) + 1][slot] - 1] for site in range(k))
    return cost + seeds - 2*min(eligible, seeds)


def receiver_rows():
    index = {state: i for i, state in enumerate(STATES)}
    neutral = fiber_kernel(WIDTH, (), ())
    rows = []
    rewards = []
    for i, (word, first, second) in enumerate(STATES):
        moves = Counter({index[(new, first, second)]: w for new, w in neutral[word].items()})
        for lane, length in enumerate((first, second)):
            def receiver(new):
                return index[(word, new, second) if lane == 0 else (word, first, new)]
            if length:
                moves[receiver(length - 1)] += 1
                if length == 1:
                    moves[receiver(2)] += 1
            elif word & (1 << (4 + lane)):
                moves[receiver(1)] += 2
                moves[index[(word ^ (1 << (4 + lane)), first, second)]] += 1
        assert sum(moves.values()) <= RATE
        moves[i] += RATE - sum(moves.values())
        rows.append(tuple(moves.items()))
        descents = sum((word >> j) & 1 and not (word >> ((j + 1) % WIDTH)) & 1
                       for j in range(WIDTH))
        charge = descents + int(bool(first or word & 16)) + int(bool(second or word & 32))
        rewards.append((charge, int(first == 2), int(second > 0), (first == 2) + (second == 2)))
    return rows, rewards


def poisson_coefficients(rows, rewards, initial):
    mass = [0] * len(rows)
    mass[initial] = 1
    error = 0
    coefficients = []
    for n in range(ORDER + 1):
        moments = [sum(p * reward[j] for p, reward in zip(mass, rewards)) for j in range(4)]
        coefficients.append((RATE**n, *moments[:3], error))
        new = [0] * len(mass)
        for p, row in zip(mass, rows):
            if p:
                for j, w in row:
                    new[j] += w*p
        error = (RATE + 1)*error + moments[3]
        mass = new
    return coefficients


def grid_point(coefficients, tick):
    """All columns use the same Poisson denominator and integer Taylor weights."""
    base = 3 * GRID
    weight = base**ORDER * factorial(ORDER)
    totals = [0] * 5
    for n, row in enumerate(coefficients):
        for i, v in enumerate(row):
            totals[i] += weight*v
        if n < ORDER:
            weight, rem = divmod(weight*tick, base*(n + 1))
            assert rem == 0
    # The exact truncation ratio has error below 1/SCALE. Round outwards.
    return [(max(F(0), F((v*SCALE)//totals[0] - 1, SCALE)),
             F((v*SCALE)//totals[0] + 2, SCALE)) for v in totals[1:]]


def certify_window():
    # Truncate the positive series beyond degree ORDER, including the larger
    # error-column growth at exponent (RATE+1)t/3 and its normalization.
    z = F(5*(RATE + 1), 3)
    tail = z**(ORDER + 1) / factorial(ORDER + 1) / (1 - z/(ORDER + 2))
    assert 24*tail < F(1, SCALE)
    # e^(16/(3*GRID)) <= 1/(1-16/(3*GRID)) for time between grid points.
    stretch = 1 / (1 - F(RATE, 3*GRID))
    rows, rewards = receiver_rows()
    fast_coeff = poisson_coefficients(rows, rewards, 1)
    slow_coeff = poisson_coefficients(rows, rewards, 8)
    fast = [grid_point(fast_coeff, j) for j in range(4*GRID + 1)]
    slow = [grid_point(slow_coeff, j) for j in range(4*GRID + 1)]
    fast_at_four = fast[-1][0][1] + 2*fast[-1][3][1]
    fast_integral = sum(stretch*(p[0][1] + 2*p[3][1]) for p in fast[1:])/GRID
    slow_lower = []
    for left, right in zip(slow, slow[1:]):
        charge = left[0][0] / stretch
        coalescence = stretch**2 * right[1][1] * right[2][1] / 2
        slow_lower.append(charge - coalescence - 2*stretch*right[3][1])
    slow_minimum = min(slow_lower)
    slow_integral = sum(slow_lower) / GRID
    assert fast_at_four < F(48, 100)
    assert fast_integral < F(273, 100)
    assert slow_minimum > F(645, 1000) and slow_integral > F(338, 100)
    return fast_at_four, fast_integral, slow_minimum, slow_integral
