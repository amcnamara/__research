"""Check signed parity transcripts on two overlapping 60-site cycles."""

from functools import cache
from itertools import combinations
from math import comb, exp, log, log2


def parity(n):
    return n.bit_count() % 2


def binary_entropy(p):
    return -p * log2(p) - (1 - p) * log2(1 - p)


def check_prices():
    sample_rate = 26 / 25
    lost = 1 / 4000
    exponent = -log(2) - sample_rate * (
        log(2) * binary_entropy(lost) + (1 - lost) * log(0.51)
    )
    deletion_mean = 60 * exp(63) * 2**-128
    rank_floor = 0.99993 / 60
    errors_per_rank = 1.041 / (10000 * rank_floor)
    read_exponent = rank_floor * (1 - binary_entropy(errors_per_rank))
    null_cost = 1.039 * (1 - binary_entropy(0.0001)) - 1
    assert exponent > 0.00453 and deletion_mean < 1e-9
    assert read_exponent > 0.0156 and null_cost > 0.037
    # Exact without-replacement check, summing even the low-probability misses.
    n = 8000
    population = 59522 * n
    m = 26 * n // 25
    good = 51 * population // 100
    hits = sum(comb(population - good, i) * comb(good, m - i)
               for i in range(m // 4000 + 1))
    assert (1 << n) * hits * (1 << 34) < comb(population, m)
    return exponent, read_exponent


def check_cycles():
    edges = [(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 0)]
    blocks = [(2**30 - 1) << (30 * i) for i in range(6)]
    rows = [blocks[u] | blocks[v] for u, v in edges]
    assert all(row.bit_count() == 60 for row in rows)
    limit = 1 << len(rows)
    code = {sum(parity((1 << u | 1 << v) & x) << i
                for i, (u, v) in enumerate(edges)) for x in range(64)}
    characters = [s for s in range(limit) if all(not parity(s & c) for c in code)]
    assert len(code) == 32 and sorted(s.bit_count() for s in characters) == [0, 4, 4, 6]
    planted = [sum(3 ** (len(rows) - (y ^ c).bit_count()) for c in code)
               for y in range(limit)]  # independent noise at probability 1/4
    total = len(code) * 4 ** len(rows)
    assert sum(planted) == total
    uniform = total // limit
    odd_sets = [sum(1 << y for y in range(limit) if parity(s & y)) for s in range(limit)]
    cube = (1 << limit) - 1
    for s in range(limit):
        coefficient = sum(w * (-1) ** parity(s & y) for y, w in enumerate(planted))
        assert coefficient == (total >> s.bit_count() if s in characters else 0)
    for size in range(4):
        for coords in combinations(range(len(rows)), size):
            counts = [0] * (1 << size)
            for y, w in enumerate(planted):
                key = sum(((y >> j) & 1) << i for i, j in enumerate(coords))
                counts[key] += w
            assert all(c == total >> size for c in counts)

    @cache
    def difference(cell):
        return abs(sum(w - uniform for y, w in enumerate(planted) if cell >> y & 1))

    @cache
    def best(cell, remaining):
        if remaining == 0:
            return difference(cell)
        return max(best(cell & odd, remaining - 1) + best(cell & ~odd, remaining - 1)
                   for odd in odd_sets)

    one = best(cube, 1)
    two = best(cube, 2)
    assert one * 16 == total
    assert two * 128 == 9 * total
    # Literal noisy/coset character check, and a single noiseless separator.
    witness = next(s for s in characters if s.bit_count() == 4)
    assert all(not parity(witness & c) for c in code)
    translation = witness & -witness
    assert all(parity(witness & (c ^ translation)) for c in code)
    # An affinely dependent query and a different query on each earlier branch.
    first, second = 15, 113
    leaves = {cube}
    for round_id in range(3):
        children = set()
        for cell in leaves:
            probe = first if round_id < 2 else (second if cell & odd_sets[first] else first ^ second)
            children.update(child for child in (cell & odd_sets[probe], cell & ~odd_sets[probe])
                            if child)
        leaves = children
    assert sum(c.bit_count() for c in leaves) == limit and len(leaves) == 4
    assert sum(difference(c) for c in leaves) <= two
    return len(code), len(characters), one / (2 * total), two / (2 * total), difference.cache_info().currsize


if __name__ == "__main__":
    print("Sampling and named-word exponents", check_prices())
    print("Code size, dual size, optimal transcript TVs and distinct priced leaves", check_cycles())
