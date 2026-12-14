"""All terminal words of the public two-address-phase circuit, without postselection."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from failed_clause_walsh_return_at_a_shared_chain_address import (
    Field, chain, classical_bit, failed, slots, transform,
)


def frequencies(tests):
    """Independent linear parts, indexed by the top set bit."""
    pivots = {}
    for column in tests:
        for r in column:
            x = r >> 1
            while x:
                i = x.bit_length()-1
                if i not in pivots:
                    pivots[i] = x
                    break
                x ^= pivots[i]
    return tuple(pivots.values())


def sector(start, rows, tests):
    """Exact law given one uniform coset. Integer denominator 2^(3r)."""
    basis = frequencies(tests)
    names = [start]
    for x in basis:
        names += [w ^ x for w in names]
    # sign(phi) as a function of the basis bits, without a full n-bit table
    dual = {}
    for x in sorted(basis):
        y = 1 << (x.bit_length()-1)
        for earlier in tuple(dual):
            if (x & dual[earlier]).bit_count() & 1:
                dual[earlier] ^= y
        dual[x] = y
    arguments = [0]
    for x in basis:
        arguments += [u ^ dual[x] for u in arguments]
    phases = [(2*chain(tests, x)+failed(rows, x)) % 4 for x in names]
    signs = [1-2*chain(tests, z) for z in arguments]
    def component(column):
        f = transform([column[p] for p in phases])
        return transform([t*s for t, s in zip(f, signs)])
    re = component((1, 0, -1, 0))
    im = component((0, 1, 0, -1))
    law = dict(zip(names, (a*a+b*b for a, b in zip(re, im))))
    assert sum(law.values()) == len(names)**3
    return law


def draw(n, rows, tests, bits):
    law = sector(bits(n), rows, tests)
    t = bits(3*(len(law).bit_length()-1))
    for x, count in law.items():
        if t < count:
            return x
        t -= count
    raise AssertionError("rank outside the probability table")


def dense(n, rows, tests):
    signs = [1-2*chain(tests, w) for w in range(1 << n)]
    phase = [failed(rows, w) % 4 for w in range(1 << n)]
    def side(quarter):
        f = [a*quarter[b] for a, b in zip(signs, phase)]
        return transform([a*b for a, b in zip(transform(f), signs)])
    return [a*a+b*b for a, b in zip(side((1, 0, -1, 0)), side((0, 1, 0, -1)))]


def signed_bit(n, rows, tests, bits, accept):
    """Acceptance law for a measured predicate, with fixed dyadic scale."""
    w = bits(n)
    return classical_bit(rows, tests, bits, w) if accept(w) else bits(1)


def same_field():
    # A hypothetical constant gap on this fixed input. Use the same q twice.
    L = 4328
    q = 1 << 72
    m = 649
    debit = 2+1024*L*(L+1)//2-L
    for k in (0, (9**m-1).bit_length()+1):
        gap = F(1, 16 << k)
        rho = 2*F(444, 10**6)*gap/20 - F(debit, q)
        gamma = rho - F(L-1, q)
        assert (gamma > 0 and q*gamma**2 >= 16*L) == (k == 0)
        print("gap divisor log2, gamma", k, float(gamma))


def main():
    same_field()
    rows = [(1, 2, 3), (1, -2, -3), (-2, 3, 4), (-1, 2, 4)]
    f = Field(4)
    seen = set()
    ranks = Counter()
    for addr in product(range(4), repeat=8):
        tests = slots(f, 4, 2, 2, 2, addr)
        if tests in seen:
            continue
        seen.add(tests)
        a = dense(4, rows, tests)
        r = len(frequencies(tests))
        ranks[r] += 1
        for start in range(16):
            law = sector(start, rows, tests)
            assert len(law) == 1 << r
            for w, count in law.items():
                assert a[w] == count << (2*(4-r))
        assert sum(a) == 16**3
    print("all four-bit terminal laws", len(seen), "by rank", sorted(ranks.items()))
    tests = ((1, 3), (5, 6))
    rows = [(1, 2)]
    a = dense(2, rows, tests)
    counts = Counter()
    total = 0
    for tape in range(1 << 18):
        def bits(n):
            nonlocal remainder
            remainder, chunk = divmod(remainder, 1 << n)
            return chunk
        remainder = tape
        total += 2*signed_bit(2, rows, tests, bits, lambda w: not failed(rows, w))-1
        if tape < 256:
            remainder = tape
            counts[draw(2, rows, tests, bits)] += 1024
    assert all(counts[w] == a[w] << 12 for w in range(4))
    assert F(total, 1 << 18) == F(sum(a[1:]), 64*128) > 0
    print("terminal counts out of 262144", sorted(counts.items()),
          "signed mean", F(total, 1 << 18))


if __name__ == "__main__":
    main()
