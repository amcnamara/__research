"""An evaluable two-chart chunk rule and finite controls for its physical obstruction."""

from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod


getcontext().prec = 50


def active_error(penalty):
    return 2 * penalty / (1 + penalty)**2


def homogeneous_weights(blocks, copies, selectors, penalty):
    packets = blocks * copies
    correct = (1 + penalty)**3 * (1 + penalty**2)
    active = 2**(selectors + blocks + 1) * (1 + penalty)**(5 * packets)
    passive = (1 + penalty)**(blocks + 1 + packets + selectors) * correct**packets
    return passive, active


def append_probabilities(prefix, extension, copies, penalty):
    pin = penalty / (1 + penalty)
    flip = active_error(penalty)
    transition = 2 * flip * (1 - flip)
    passive = active = F(1)
    last = prefix[-1] if prefix else None
    for position, bit in enumerate(extension, start=len(prefix)):
        passive *= pin if bit else 1 - pin
        if position % copies == 0:
            active *= F(1, 2)
        else:
            active *= transition if bit != last else 1 - transition
        last = bit
    return passive, active


def chunk_table(prefix, length, copies, penalty, chart_weights):
    """Conditional on the emitted prefix, with both charts updated by Bayes' rule."""
    likelihoods = append_probabilities((), prefix, copies, penalty)
    posterior = [w * z for w, z in zip(chart_weights, likelihoods)]
    total = sum(posterior)
    table = {}
    for word in product(range(2), repeat=length):
        conditional = append_probabilities(prefix, word, copies, penalty)
        table[word] = sum(w * z for w, z in zip(posterior, conditional)) / total
    return table


def check_chunks():
    count = 0
    for penalty in (F(1, 3), F(1, 8), F(1, 128)):
        weights = homogeneous_weights(2, 3, 7, penalty)
        # Independent direct enumeration of two Markov blocks, for every prefix.
        p = active_error(penalty)
        pair_diff = p * (1-p) + (1-p) * p
        direct = {}
        for w in product(range(2), repeat=6):
            nflip = sum(w[i] != w[i-1] for i in (1, 2, 4, 5))
            active = F(1, 4) * pair_diff**nflip * (1-pair_diff)**(4-nflip)
            passive = penalty**sum(w) / (1+penalty)**6
            direct[w] = (weights[0]*passive + weights[1]*active) / sum(weights)
        assert sum(direct.values()) == 1
        for n in range(6):
            for prefix in product(range(2), repeat=n):
                mass = sum(p for w, p in direct.items() if w[:n] == prefix)
                for length in range(1, min(3, 6-n)+1):
                    table = chunk_table(prefix, length, 3, penalty, weights)
                    assert sum(table.values()) == 1
                    for z, value in table.items():
                        truth = sum(p for w, p in direct.items() if w[:n+length] == prefix+z)
                        assert value * mass == truth
                        count += 1
    return count


def positive_writes(table):
    length = len(next(iter(table)))
    e = min(table.values()) / (8*length)
    labels = {}
    for label in table:
        labels[label] = sum(p * prod((1-e if b == c else -e)/(1-2*e)
                                     for b, c in zip(label, w)) for w, p in table.items())
    assert min(labels.values()) > 0 and sum(labels.values()) == 1
    for word, p in table.items():
        assert sum(weight * prod(1-e if b == c else e for b, c in zip(label, word))
                   for label, weight in labels.items()) == p


def decimal(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def entropy(joint, key):
    marginal = defaultdict(F)
    for (word, chart), weight in joint.items():
        marginal[key(word, chart)] += weight
    return -sum(decimal(v) * decimal(v).ln() for v in marginal.values() if v)


def chart_likelihood(word, chart):
    value = F(1)
    for j, bit in enumerate(word):
        start = 3 * (j//3)
        last = 0 if j == start else word[j-1]
        bias = F(1 + (sum(word[:start]) + 2*last + chart + j) % 5, 6)
        value *= bias if bit else 1-bias
    return value


def check_chart_information():
    k = 4
    weights = (F(1, 2), F(1, 3), F(1, 6))
    tol = Decimal("1e-43")
    comparisons = 0
    for f in (F(1, 5), F(1, 2)):
        joint = {}
        divergence = Decimal(0)
        for phases in product(range(2), repeat=k):
            for errors in product(range(2), repeat=k):
                w = tuple(b for phase, error in zip(phases, errors)
                          for b in (phase, phase ^ error, phase))
                target = F(1, 2**k) * f**sum(errors) * (1-f)**(k-sum(errors))
                values = [v * chart_likelihood(w, l) for l, v in enumerate(weights)]
                q = sum(values)
                divergence += decimal(target) * decimal(target/q).ln()
                for l, value in enumerate(values):
                    joint[w, l] = target * value / q
        assert sum(joint.values()) == 1
        h = -decimal(f)*decimal(f).ln() - decimal(1-f)*decimal(1-f).ln()
        mutual_total = charge_total = Decimal(0)
        for j in range(0, 3*k, 3):
            def projected(indices, label):
                return entropy(joint, lambda w, l: (w[:j], tuple(w[j+i] for i in indices),
                                                     l if label else None))
            mutual = (projected((0, 1), True) + projected((1, 2), True)
                      - projected((1,), True) - projected((0, 1, 2), True))
            charge = (projected((), True) + projected((0, 1, 2), False)
                      - projected((), False) - projected((0, 1, 2), True))
            assert mutual + charge + tol >= h
            mutual_total += mutual
            charge_total += charge
            comparisons += 1
        assert charge_total <= Decimal(3).ln() + tol
        assert divergence + tol >= mutual_total
        assert divergence + Decimal(3).ln() + tol >= k * h
    return comparisons


def check_pins():
    transitions = 0
    for lam in (F(1, 3), F(1, 8), F(1, 128)):
        b = active_error(lam)
        powers = [(1-b)**24, b**24]
        odds = (2*lam/(1+lam**2))**24
        d = odds / (1+odds)
        for n in range(1, 6):
            table = defaultdict(F)
            for w in product(range(2), repeat=n+1):
                table[w[0], w[1]] += prod(powers[x ^ y] for x, y in zip(w, w[1:]))
            for x, y in product(range(2), repeat=2):
                row = table[x, 0] + table[x, 1]
                assert table[x, y] / row == (d if x != y else 1-d)
                transitions += 1
    for side in (4, 6, 8, 10, 12):
        boundary = 0
        for i, j in product(range(side), repeat=2):
            for dx, dy in ((2*j, 0), (2*j+1, 0), (0, 2*i), (0, 2*i+1)):
                a, b = (i+dx) % side, (j+dy) % side
                if (a, b) != (i, j):
                    boundary += (i < side//2) != (a < side//2)
        assert boundary == side**2
    for i in range(1, 20, 2):
        k = i**2
        assert isqrt(121*k+1) + 1 == 11*i+1
    assert 4 * (92+13248) < 2**31
    assert 2**(96*18) > 2**52
    for exponent in (95, 100, 120):
        p = Decimal(2) ** -exponent
        a = Decimal(2) / 3
        bracket = 3 * (p**a + (1-p)**a).ln() + 46*(1-p).ln() - 3312*(1+4*p).ln()
        assert bracket >= p**a / 2
    return transitions


if __name__ == "__main__":
    chunks = check_chunks()
    for length in range(1, 5):
        positive_writes(chunk_table((1, 0), length, 24, F(1, 8), (F(2), F(3))))
    info = check_chart_information()
    pins = check_pins()
    print(f"Verified {chunks} chart chunk probabilities and four positive-write inversions.")
    print(f"Verified {info} posterior information inequalities and {pins} pinned vertex entries.")
    print("Verified five selector half cuts and the original-strength exponent constants.")
