"""Small independent tests of the additive support obstructions."""
from collections import Counter
from itertools import combinations
from random import Random


def multiply(a, b, k, modulus):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> k:
            a ^= modulus
    return out


def rank(words):
    pivots = {}
    for row in words:
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def multiplicity(words):
    counts = Counter(a ^ b for a, b in combinations(words, 2))
    return 2 * max(counts.values(), default=0)


def main():
    rng = Random(491)
    pair_checks = 0
    for k, modulus in [(2, 7), (3, 11), (4, 19), (5, 37), (6, 67), (7, 131), (8, 283)]:
        q = 1 << k
        graph = {x | (multiply(x, multiply(x, x, k, modulus), k, modulus) << k) for x in range(q)}
        assert multiplicity(graph) == 2
        assert k < 3 or rank(graph) == 2 * k
        pair_checks += q * (q - 1) // 2
        for errors in (1, 3, 7):
            noisy = graph | {rng.randrange(q * q) for _ in range(errors)}
            assert multiplicity(noisy) <= 2 + 2 * errors

    sidon_nodes = 0
    total_nodes = 0
    for _ in range(400):
        leaves = [{rng.randrange(256)} for _ in range(6)]
        values = leaves[:]
        for _ in range(24):
            a, b = rng.choices(values, k=2)
            values.append(a | b if rng.randrange(2) else {x ^ y for x in a for y in b})
            words = values[-1]
            d = multiplicity(words)
            assert len(words) <= (d + 2) ** 2 * len(values)
            if d <= 2:
                assert len(words) <= 3 * len(values)
                sidon_nodes += 1
            total_nodes += 1
    crossed = 0
    for s in range(1, 9):
        ones = (1 << s) - 1
        for x, y in combinations(range(1 << s), 2):
            assert (x & (ones ^ y)) or (y & (ones ^ x))
            crossed += 1
    print(f'{pair_checks} cube differences, {total_nodes} DAG nodes ({sidon_nodes} Sidon), {crossed} fooling pairs')


if __name__ == '__main__':
    main()
