"""Exact prefix measurements, adversarial approximation errors and stopping laws."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random

from prefix_masses_for_sparse_quantum_simulation import (
    discover_from_prefixes, lower_leaf_weights, measured_prefix,
)
from sparse_oracle_state_and_probability_proxies import FiniteCircuit


def circuits(stats):
    rng = Random(997)
    for bits, q, observable, phase in product((2, 3), (1, 2, 3), (False, True), (False, True)):
        n = 1 << bits
        layers = []
        for _ in range(q+1):
            order = rng.sample(range(2*n), 2*n)
            layers.append([(order[i], order[i+1], F(3, 5), F(4, 5)) for i in range(0, 2*n, 2)])
        circ = FiniteCircuit(n, layers, [i%3 for i in range(2*n)], phase)
        true = set(rng.sample(range(n), 2))
        known = frozenset({min(true)})
        f, g = circ.reference_weights(known, observable)
        for length in range(bits+1):
            for p in range(1<<length):
                prob, denom = measured_prefix(circ, known, p, length, observable)
                exact = sum(f[j]+g[j] for j in range(n) if j>>(bits-length)==p)
                assert 0 <= prob <= 1 and prob*denom == exact
                stats["direct forward and dephased reverse prefix observations"] += 1
        for noise in (-1, 0, 1):
            def estimate(ref, p, length, delta):
                prob, denom = measured_prefix(circ, ref, p, length, observable)
                return denom*prob+delta*noise*(-1)**(p+length)
            found, reads, measures = discover_from_prefixes(bits, q, len(true), F(1, 4), observable,
                                                           estimate, true.__contains__)
            _, a = circ.forward(found)
            _, b = circ.forward(true)
            if observable:
                a, b = circ.distribution(a), circ.distribution(b)
            assert sum((x-y)**2 for x, y in zip(a, b)) <= F(1, 16)
            assert reads <= n
            stats["prefix-controlled complete circuit approximations"] += 1
            stats["circuit prefix tests at both tolerance endpoints"] += measures


def huge_prefixes(stats):
    rng = Random(37017)
    for bits in (8, 48, 129, 513):
        n = 1 << bits
        points = {rng.randrange(n): F(1, 2**j) for j in range(2, 9)}
        diffuse = F(1, 4)
        def mass(p, length):
            return diffuse/(1<<length)+sum(w for j, w in points.items() if j>>(bits-length)==p)
        for delta in (F(1, 16), F(1, 128), F(1, 1024)):
            for salt in range(5):
                def estimate(p, length):
                    return mass(p, length)+delta*((p+length+salt)%3-1)
                kept, calls = lower_leaf_weights(bits, delta, estimate)
                tested = set(points) | set(kept) | {rng.randrange(n) for _ in range(10)}
                for j in tested:
                    actual = points.get(j, 0)+diffuse/n
                    assert 0 <= actual-kept.get(j, 0) <= 3*delta
                assert calls <= 1+2*bits/delta
                stats["implicit binary-address leaves checked after prefix pruning"] += len(tested)
                stats["implicit prefix evaluations"] += calls


def stopping_laws(stats):
    for support_size, seed, length in product(range(1, 6), range(5), (3, 7, 13)):
        full = (1<<support_size)-1
        threshold = F(1, 8)
        @cache
        def bad_probability(known):
            if known == full:
                return F(0)
            unscaled = {i: 1 + (3*i+seed+2*known)%7 for i in range(support_size) if not known>>i & 1}
            weights = {i: F(v, 9*support_size+2*known) for i, v in unscaled.items()}
            mass = sum(weights.values())
            no_hit = (1-mass)**length
            result = no_hit * (mass > threshold)
            for i, weight in weights.items():
                result += (1-no_hit)*weight/mass*bad_probability(known | 1<<i)
            assert result <= (support_size-known.bit_count()+1)*(1-threshold)**length
            stats["adaptive discovery stopping probabilities"] += 1
            return result
        assert 0 <= bad_probability(0) <= 1


def thresholds(stats):
    step = F(1, 32)
    grid = [j*step for j in range(33)]
    for j in range(129):
        p = F(j, 128)
        uncertain = [x for x in grid if abs(p-x) < step]
        for answers in product((0, 1), repeat=len(uncertain)):
            extra = [x for x, yes in zip(uncertain, answers) if yes]
            accepted = [x for x in grid if x <= p-step]+extra
            approx = max(accepted, default=F(0))
            assert abs(p-approx) <= 2*step
            stats["total separator grids with arbitrary gap answers"] += 1


def main():
    stats = Counter()
    circuits(stats)
    huge_prefixes(stats)
    stopping_laws(stats)
    thresholds(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
