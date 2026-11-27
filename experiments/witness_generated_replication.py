"""Witness costs, exact-optimum versus period, and transcript decisions."""

from functools import reduce
from itertools import combinations, product
from math import gcd
from random import Random

from packing_replication_semigroups import basis


def trial(costs, k):
    # Generate histogram possibilities directly from the distinguished state's counts.
    seen = set()
    def add(i, base, bit_sums):
        physical = base + sum(sum(basis(1 << j))*hits for j, hits in enumerate(bit_sums))
        if physical > k:
            return
        if i == len(costs):
            seen.add(physical)
            return
        g = costs[i]
        for n in range((k-physical)//g + 1):
            add(i+1, base+n, [hits+n*((g-1) >> j & 1) for j, hits in enumerate(bit_sums)])
    add(0, 0, [0]*max(costs).bit_length())
    reach = {0}
    for n in range(1, k+1):
        if any(n-g in reach for g in costs):
            reach.add(n)
    assert seen == reach
    return len(reach)


def adaptive(rng, bits):
    # The oracle query chosen at each step depends on all preceding replies.
    table = {p: rng.randrange(2) for i in range(bits) for p in product(range(2), repeat=i)}
    truth = ()
    for _ in range(bits):
        truth += (table[truth],)
    valid = [w for w in product(range(2), repeat=bits) if all(not b or table[w[:i]] for i, b in enumerate(w))]
    assert max(valid) == truth
    def cost(w):
        return (1 << bits)-sum(b << (bits-i-1) for i, b in enumerate(w))
    assert min(map(cost, valid)) == cost(truth)


if __name__ == '__main__':
    rng = Random(15172)
    total = sum(trial(coins, 25) for n in (1, 2, 3) for coins in combinations(range(1, 10), n))
    for _ in range(80):
        adaptive(rng, rng.randrange(1, 7))
    primes = (2, 3, 5, 7, 11, 13)
    m = 30030
    for bits in product(range(2), repeat=6):
        d = reduce(gcd, [m]+[m//p for p, ok in zip(primes, bits) if ok])
        assert [int(d % p != 0) for p in primes] == list(bits)
    print(total, 'replication histogram targets; 80 adaptive transcripts; 64 parallel period decodings')
