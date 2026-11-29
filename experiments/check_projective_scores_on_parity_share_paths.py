"""Compare literal signed witnesses, both pin tests, and the field transfer on parity shares."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from random import Random

from check_integer_counts_from_cube_root_prime_scores import satisfied, witness_score
from check_sat_from_projective_support_bits import mask_cycle
from pinned_gate_sign_cnf import zero_pad_rows
from projective_scores_on_parity_share_paths import (
    ensemble_counts, parity_path_rows, path_score, read_parity_path,
)


def dual_words(syndromes):
    """Enumerate row combinations of the binary check matrix with their character signs."""
    terms = []
    for selected in product(range(2), repeat=len(syndromes)):
        word = 0
        for i, use in enumerate(selected):
            if use:
                word ^= 7 << (2*i)
        sign = (-1) ** sum(x*b for x, b in zip(selected, syndromes))
        terms.append((word, sign))
    return terms


def monomial(word, weights):
    return prod(pair[word >> i & 1] for i, pair in enumerate(weights))


def check_literal_laws():
    samples = dual_checks = missed = 0
    for edges, primes in ((1, (2, 3, 5)), (2, (2, 3, 5)), (3, (2, 3))):
        names = 2*edges + 1
        for syndromes in product(range(2), repeat=edges):
            if edges == 3 and syndromes not in ((0, 0, 0), (1, 0, 1)):
                continue
            rows = parity_path_rows(syndromes)
            words = [w for w in range(1 << names) if satisfied(w, rows)]
            assert len(words) == 2**(edges + 1)
            ordered = read_parity_path(rows)
            dual = dual_words(syndromes)
            for prime in primes:
                points = [(1, x) for x in range(prime)] + [(0, 1)]
                nonzero = compatible = total = 0
                for weights in product(points, repeat=names):
                    terms = [monomial(w, weights) for w in words]
                    value = sum(terms) % prime
                    assert value == path_score(prime, ordered, dict(enumerate(weights, 1)))
                    nonzero += value != 0
                    compatible += any(terms)
                    total += 1
                    if prime != 2:
                        transformed = [((a+b) % prime, (a-b) % prime) for a, b in weights]
                        fourier_terms = [sign*monomial(w, transformed) for w, sign in dual]
                        assert (sum(fourier_terms) - (1 << edges)*value) % prime == 0
                        if value == 0 and any(terms) and any(fourier_terms):
                            missed += 1
                        dual_checks += 1
                assert (nonzero, compatible, total) == ensemble_counts(prime, edges)
                samples += total
    assert missed > 0
    return samples, dual_checks, missed


def check_relabelling():
    rng = Random(239)
    cases = 0
    for edges in (1, 2, 5, 25):
        sites = 2*edges + 1
        for _ in range(12):
            syndromes = [rng.randrange(2) for _ in range(edges)]
            rows = parity_path_rows(syndromes)
            renamed = list(range(1, sites + 1))
            rng.shuffle(renamed)
            rows = [tuple(renamed[abs(v)-1] if v > 0 else -renamed[abs(v)-1]
                          for v in rng.sample(row, 3)) for row in rows]
            rng.shuffle(rows)
            prime = 19
            weights = {name: rng.choice([(1, z) for z in range(prime)] + [(0, 1)])
                       for name in renamed}
            score = path_score(prime, read_parity_path(rows), weights)
            # A reverse transfer follows the original path names in the opposite direction.
            a, b = weights[renamed[-1]]
            for i in reversed(range(edges)):
                c, d = weights[renamed[2*i+1]]
                if syndromes[i]:
                    c, d = d, c
                x, y = weights[renamed[2*i]]
                a, b = x*(c*a+d*b) % prime, y*(d*a+c*b) % prime
            assert score == (a+b) % prime
            cases += 1
    return cases


def check_connected_controls():
    rng = Random(173)
    edges, names = 2, 5
    syndromes = (1, 0)
    head = parity_path_rows(syndromes)
    totals = []
    for count in (0, 1):
        control = mask_cycle(5, 0, count)
        shifted = [tuple(v + names if v > 0 else v - names for v in row)
                   for row in control]
        pads = tuple(range(names + 6, names + 9))
        rows = [*head, *shifted, *zero_pad_rows(pads), (2, names + 2, -pads[0])]
        size = names + 8
        words = [w for w in range(1 << size) if satisfied(w, rows)]
        assert len(words) == count * 2**(edges + 1)
        assert max(Counter(abs(v) for row in rows for v in row).values()) == 8
        for _ in range(40):
            weights = rng.choices([(1, z) for z in range(5)] + [(0, 1)], k=size)
            path = path_score(5, read_parity_path(head), dict(enumerate(weights, 1)))
            tail = prod(b for _, b in weights[names:names+5]) * prod(a for a, _ in weights[-3:])
            assert witness_score(words, weights, 5) == count * path * tail % 5
        totals.append(len(words))

    # Every logical syndrome is admitted, with an actual connected proper print.
    rows = []
    for i in range(edges):
        h, k, t = range(names + 3*i + 1, names + 3*i + 4)
        rows.extend(zero_pad_rows((h, k, t)))
        rows.extend(((2*i+1, 2*i+3, -h), (2*i+2, 2*i+3, -k)))
    size = names + 3*edges
    words = [w for w in range(1 << size) if satisfied(w, rows)]
    assert words == list(range(1 << names))
    assert max(Counter(abs(v) for row in rows for v in row).values()) == 8
    for _ in range(40):
        weights = rng.choices([(1, z) for z in range(5)] + [(0, 1)], k=size)
        expected = prod(a+b for a, b in weights[:names]) * prod(a for a, _ in weights[names:])
        assert witness_score(words, weights, 5) == expected % 5
    return totals, len(words)


def check_registered_bound():
    root = 2049
    sites = root**3
    edges = (sites - 1) // 2
    prime = next(p for p in range(32*root, 64*root)
                 if all(p % i for i in range(2, isqrt(p) + 1)))
    k = prime + 1
    exponent = Fraction(2*edges, k*k)
    pin_failure = Fraction(4, k*k) + Fraction(20*edges, k*k*(k-2))
    assert exponent > Fraction(3, 2) and pin_failure < Fraction(1, 1000)
    return edges, sites, prime, float(exponent), float(pin_failure)


if __name__ == "__main__":
    print("Signed projective evaluations, dual identities and double-pin misses", check_literal_laws())
    print("Renamed clause orders and independent reverse contractions", check_relabelling())
    print("Empty, isolated and unrestricted logical controls", check_connected_controls())
    print("Registered edges, names, prime, extinction exponent and pin failure bound",
          check_registered_bound())
