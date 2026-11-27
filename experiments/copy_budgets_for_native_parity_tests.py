"""Finite checks of tuple compression, extraction, capacity, and matched-pair learning."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import sqrt


def xor(values):
    result = 0
    for value in values:
        result ^= value
    return result


def sign(mask, word):
    return (-1) ** ((mask & word).bit_count() % 2)


def close(a, b):
    assert abs(a-b) < 1e-10, (a, b)


def tuple_counts(k, t):
    counts = [1] + [0]*k
    for _ in range(t):
        counts = [(m*counts[m-1] if m else 0) + ((k-m)*counts[m+1] if m < k else 0)
                  for m in range(k+1)]
    return counts


def check_tensor(k, t):
    d = 4
    tuples = list(product(range(k), repeat=t))
    parities = [xor(1 << i for i in row) for row in tuples]
    counts = Counter(parities)
    by_size = tuple_counts(k, t)
    assert all(counts[s] == by_size[s.bit_count()] for s in range(1 << k))
    p = {s: count/len(tuples) for s, count in counts.items()}
    norm = sum(sqrt(a*(1-a)) for a in p.values())
    q = {s: sqrt(a*(1-a))/norm for s, a in p.items()}
    assert norm**2 <= len(p)-1+1e-12
    amplitude = Counter()
    centered = [0.0]*d
    collision = 0.0
    baseline_differences = 0
    guessing_tests = 0
    for rows in product(range(d), repeat=k):
        frequency = {s: xor(rows[i] for i in range(k) if s >> i & 1) for s in p}
        labels = [frequency[s] for s in parities]
        # A planted tensor projector with a tuple-dependent disturbance.
        target = [sign(z, 1) * (-1 if j % 11 == 8 and sum(rows) % 2 else 1)
                  / sqrt(len(tuples)) for j, z in enumerate(labels)]
        compressed = {s: sum(v for v, h in zip(target, parities) if h == s)/sqrt(counts[s])
                      for s in p}
        acceptances = [sum(sign(z, w)*v for z, v in zip(labels, target))**2/len(tuples)
                       for w in range(d)]
        baseline = sum(acceptances)/d
        independent = sum(v*w/len(tuples)
                          for i, v in enumerate(target) for j, w in enumerate(target)
                          if all(rows[a] == rows[b] for a, b in zip(tuples[i], tuples[j])))
        baseline_differences += abs(independent-baseline) > 1e-10
        for x, acceptance in enumerate(acceptances):
            avg = 0.0
            for s in p:
                for h in p:
                    combined = frequency[s] ^ frequency[h]
                    if combined:
                        entry = compressed[s]*compressed[h]*sign(combined, x)
                        amplitude[s,h,x] += entry/d**k
                        avg += sqrt(p[s]*p[h])*entry
            close(acceptance - baseline, avg)
            centered[x] += avg/d**k

        walk = [sum(prob for s, prob in p.items() if frequency[s] == z) for z in range(d)]
        collision += sum((mass-1/d)**2 for mass in walk)/d**k
        expected_success = sum(sqrt(mass) for mass in walk)**2/d
        for x in range(d):
            values = [sum(sqrt(mass/d)*sign(z, x ^ y) for z, mass in enumerate(walk))
                      for y in range(d)]
            close(sum(v*v for v in values), 1.0)
            close(values[x]**2, expected_success)
            guessing_tests += 1
    if t >= 2:
        assert baseline_differences > 0
    close(collision, (1-1/d)*sum(mass**2 for mass in p.values()))
    for x, advantage in enumerate(centered):
        actual = 4*sum(q[h]*amplitude[s,h,x]**2 for s in p for h in p if s != h)
        assert actual + 1e-12 >= 4*advantage**2/norm**2
    return guessing_tests, baseline_differences


def paired_readout():
    # Small address-register analog with two pairs, two original bits, three copies.
    d = 4
    witness = 2
    checked = 0
    for rows in product(range(d), repeat=4):
        parity_rows = [rows[0]^rows[1], rows[2]^rows[3]]
        passed = Counter()
        rank_success = 0
        for observed in product(range(2), repeat=3):
            system = [parity_rows[j] for j in observed]
            learned = len({tuple(sign(v, x) for v in system) for x in range(d)}) == d
            rank_success += learned
            for x in range(d):
                guesses = [y for y in range(d) if all(sign(v, x)==sign(v, y) for v in system)]
                passed[x] += guesses == [witness]
        for x in range(d):
            assert Fraction(passed[x], 8) - Fraction(sum(passed.values()), 8*d) == (
                Fraction(rank_success, 8) * (int(x == witness)-Fraction(1, d)))
            checked += 1
    return checked


if __name__ == "__main__":
    capacities = wrong_baselines = 0
    for k, t in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 2)):
        cases, changed = check_tensor(k, t)
        capacities += cases
        wrong_baselines += changed
    print("Tensor capacity probabilities, differing independent-copy baselines, matched-word tests:",
          capacities, wrong_baselines, paired_readout())
