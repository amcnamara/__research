"""Independent prime-field checks of interpolation, literal padding and integer recovery."""

from itertools import product
from math import isqrt, prod
from random import Random

from counting_witnesses_from_prime_field_scores import (
    decoded_constant, integer_from_residues, prime_residue_from_scores, recovery_primes,
)
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def value(coefficients, x, prime):
    return sum(c * pow(x, i, prime) for i, c in enumerate(coefficients)) % prime


def check_decoding():
    # Every received length-five word, including the 500 outside all radius-one balls.
    p = 5
    xs = (4, 2, 0, 3, 1)
    targets = {}
    for poly in product(range(p), repeat=3):
        word = tuple(value(poly, x, p) for x in xs)
        targets[word] = poly[0]
        for i in range(len(word)):
            for delta in range(1, p):
                received = word[:i] + ((word[i] + delta) % p,) + word[i+1:]
                assert received not in targets
                targets[received] = poly[0]
    for received in product(range(p), repeat=len(xs)):
        assert decoded_constant(zip(xs, received), 2, p) == targets.get(received)
    assert len(targets) == 2625

    rng = Random(41073)
    trials = 0
    for p, degree, budget in ((7, 0, 2), (17, 4, 5), (101, 8, 12), (1031, 6, 125)):
        xs = rng.sample(range(1, p), degree + 2 * budget + 1)
        for errors in (0, 1, budget // 2, budget):
            for degree_used in (-1, 0, degree):
                poly = [rng.randrange(p) for _ in range(degree_used + 1)]
                ys = [value(poly, x, p) for x in xs]
                for i in rng.sample(range(len(xs)), errors):
                    ys[i] = (ys[i] + rng.randrange(1, p)) % p
                assert decoded_constant(zip(xs, ys), degree, p) == (poly[0] if poly else 0)
                trials += 1
    return 5**5, trials


def satisfied(word, rows):
    return all(any((word >> (abs(v) - 1) & 1) == (v > 0) for v in row) for row in rows)


def witness_score(words, weights, prime):
    return sum(prod(pair[word >> i & 1] for i, pair in enumerate(weights))
               for word in words) % prime


def check_crt():
    schedules = 0
    for n in (1, 16, 32, 64):
        lower = 512 * (n + 1)
        for bits in sorted({0, n // 2, n}):
            primes = recovery_primes(n, bits)
            assert primes == [i for i in range(lower + 1, primes[-1] + 1)
                              if all(i % j for j in range(2, isqrt(i) + 1))]
            assert prod(primes[:-1]) <= 2**bits < prod(primes)
            for p in primes:
                size = p**3 // 32**3
                assert (p - 1)**3 < 32**3 * size <= p**3
            for count in (0, 1, 2**bits):
                assert integer_from_residues(primes, [count % p for p in primes]) == count
            schedules += 1

    # The connected 16-site positive chain forbids three consecutive zeros.
    n = 16
    rows = [(i, i + 1, i + 2) for i in range(1, n - 1)]
    words = [word for word in range(1 << n) if satisfied(word, rows)]
    truth_count = len(words)
    primes = recovery_primes(n, n)
    residues = []
    trials = []

    def chain_score(p, weights):
        a, b, c = 1, 0, 0  # Prefix words ending with 0, 1, or 2 trailing zeros.
        for zero, one in weights:
            a, b, c = (one * (a + b + c) % p, zero * a % p, zero * b % p)
        return (a + b + c) % p

    for p in primes:
        weights = [(1, i * 13 % p) for i in range(n)]
        assert chain_score(p, weights) == witness_score(words, weights, p)
        result, trial = noisy_curve(p, rows, n, 200, p + 17, chain_score)
        assert result == truth_count % p
        residues.append(result)
        trials.append(trial)
    assert max(primes) < truth_count == integer_from_residues(primes, residues) == 19513
    return schedules, primes, trials, truth_count


def reverse_padding(prime, tail):
    # Index by the first pair of a suffix and prepend one site at a time.
    left, right = tail[-5:-3]
    a, b, c, d = [x * y % prime for x in left for y in right]
    for zero, one in reversed(tail[:-5]):
        a, b, c, d = (zero * b % prime, zero * (c + d) % prime,
                      one * (a + b) % prime, one * c % prime)
    return (a + b + c + d) * prod(zero for zero, _ in tail[-3:]) % prime


def verify_print(core, sites, size, join, rows):
    pads = tuple(range(size - 2, size + 1))
    expected = set(core)
    for i in range(sites + 1, size - 4):
        expected.add((i, i + 1, i + 2))
        expected.add((-i, -(i + 1), -(i + 2)))
    expected.update(tuple(-v if word >> j & 1 else v for j, v in enumerate(pads))
                    for word in range(1, 8))
    expected.add((join, -pads[0], sites + 1))
    assert len(rows) == len(expected) and set(rows) == expected


def noisy_curve(prime, core, sites, size, seed, head_score):
    join = 1
    noise = Random(seed + 1)
    calls = mistakes = 0
    first_print = None

    def score(p, rows, weights):
        nonlocal calls, mistakes, first_print
        if first_print is None:
            verify_print(core, sites, size, join, rows)
            first_print = rows
        assert p == prime and len(weights) == size and rows is first_print
        calls += 1
        head = head_score(p, weights[:sites])
        tail = reverse_padding(p, weights[sites:])
        assert tail != 0
        answer = head * tail % p
        if noise.randrange(3) == 0:
            mistakes += 1
            answer = (answer + noise.randrange(1, p)) % p
        return answer

    got = prime_residue_from_scores(prime, core, sites, size, join, score, Random(seed))
    symbols = 64 * (sites + 1) + 1
    assert 0 < mistakes < calls <= symbols
    assert symbols - calls + mistakes <= (symbols - 2 * sites - 1) // 2
    return got, (calls, mistakes, symbols - calls)


def check_padding():
    core = ((-1, 2, 3), (1, -2, 3))
    sites, size = 3, 10
    rows = ternary_padded_formula(core, sites, size, 1)
    verify_print(core, sites, size, 1, rows)
    full = [word for word in range(1 << size) if satisfied(word, rows)]
    head = [word for word in range(1 << sites) if satisfied(word, core)]
    rng = Random(7891)
    shapes = 0
    for prime in (3, 5, 17):
        points = [(1, x) for x in range(prime)] + [(0, 1)]
        for _ in range(32):
            weights = rng.choices(points, k=size)
            direct = witness_score(full, weights, prime)
            factored = witness_score(head, weights[:sites], prime) * reverse_padding(prime, weights[sites:])
            assert direct == factored % prime
            shapes += 1
    prime = 1031
    registered = prime**3 // 32**3
    assert (prime - 1)**3 < registered * 32**3 <= prime**3
    def literal_curve(rows, length, seed):
        words = [x for x in range(1 << sites) if satisfied(x, rows)]
        result, counts = noisy_curve(prime, rows, sites, length, seed,
                                     lambda p, weights: witness_score(words, weights, p))
        assert result == len(words)
        return counts

    short = literal_curve(core, 200, 814)
    assert short[-1] > 0  # A genuinely zero padding denominator occurs.
    complete = literal_curve(((1, 2, 3),), registered, 5792)
    return shapes, short, registered, complete


if __name__ == "__main__":
    print("All received words and additional corrupted polynomials", check_decoding())
    print("Prime schedules and connected count reconstruction", check_crt())
    print("Literal joint scores, short curve, registered size and curve", check_padding())
