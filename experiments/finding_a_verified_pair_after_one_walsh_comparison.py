"""Search for a verified endpoint pair, with only individual sign and relation calls.

No row counts, partner lists, index of an exceptional row or known witness.
The full-table benchmarks are separate and run only at small sizes.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import ceil, log, sqrt
from random import Random
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, bad, source
from listing_two_phase_words_with_conditional_walsh_queries import list_scalar
from pricing_a_pair_after_one_walsh_comparison import entry, raw
from quantum_source_fingerprint import fwht
from sampling_a_prefix_through_shared_coherent_memory import original_scores


def swap(k, x):
    return sum((x >> j & 1) << (j ^ 1) for j in range(2*k))


def phase(k, x):
    return (-1)**sum(((x >> (2*j)) & 3) != 0 for j in range(k))


def find(k, f, g, accepted, epsilon, cap, failure, seed):
    """Find any passing pair with a declared lower mass and dense-line cap.

    cap bounds, on each side, the number of lines at least epsilon/8 full.
    Failure is permitted on a missed promise. Every returned pair is checked.
    """
    if not 0 < epsilon <= 1 or not 0 < failure < 1 or cap < 1:
        raise ValueError("invalid success, size or confidence bound")
    width = 2*k
    rng = Random(seed)
    charges = Counter()

    def check(i, j):
        charges['verification'] += 1
        return accepted(i, j)

    def draw():
        return rng.getrandbits(width)

    for _ in range(ceil(24/epsilon*log(4/failure))):
        i, j = draw(), draw()
        if check(i, j):
            return (i, j), charges

    level = 0
    while Fraction(1, 4**level) > epsilon/(4*cap):
        level += 1
    for r in range(level+1):
        for side, sign in enumerate((g, f)):
            def read(z, _):
                charges['g' if side == 0 else 'f'] += 1
                return phase(k, z)*sign(z)
            heavy = list_scalar(width, read, Fraction(1, 2**r),
                                failure/(4*(level+1)), rng, exact=True)
            charges['listed'] += len(heavy)
            for w in heavy:
                anchor = swap(k, w)
                for _ in range(ceil(8/epsilon*log(4/failure))):
                    pair = (anchor, draw()) if not side else (draw(), anchor)
                    if check(*pair):
                        return pair, charges
    return None, charges


def transform(k, f):
    n, s = 4**k, 2**k
    spectrum = fwht(phase(k, i)*f[i] for i in range(n))
    return [(-1)**k*phase(k, i)*spectrum[swap(k, i)]/s for i in range(n)]


def mass(k, f, g, accepted):
    n, s = 4**k, 2**k
    d = 2*(1-sqrt((n+2*s)/(2*n+2*s)))
    u, v = sum(f)/n, sum(g)/n
    x, y = transform(k, g), transform(k, f)
    total = positive = hit = maximum = 0
    for i, j in product(range(n), repeat=2):
        if entry(k, i, j) < 0:
            continue
        l, r = f[i]+y[j]-d*u, g[j]+x[i]-d*v
        p = (l+r)**2/(4*n*(n+2*s))
        q = (l-r)**2/(4*n*(n+2*s))
        total += p+q
        assert p+q <= (6+x[i]**2+y[j]**2)/n**2+1e-12
        if accepted(i, j):
            maximum = max(maximum, p)
            positive += p
            hit += p+q
    assert abs(total-1) < 1e-9
    return positive, hit, maximum


def shapes():
    for k in (1, 2, 3, 4):
        n, s = 4**k, 2**k
        d = (n-1)//3
        r = (n-1)*2//3
        f = [entry(k, i, r ^ d) for i in range(n)]
        g = [entry(k, r, j) for j in range(n)]
        assert transform(k, g)[r] == s
        match = mass(k, f, g, lambda i, j: i ^ j == d)
        star = mass(k, f, g, lambda i, j: i == r)
        assert abs(match[0]-2/(n+s)) < 1e-12 and abs(match[0]-match[1]) < 1e-12
        delta = 2*(1-sqrt((n+2*s)/(2*n+2*s)))
        expected = ((2*s+2-2*delta/s)**2+((n+s)//2-1)*(s+2-2*delta/s)**2)/(4*n*(n+2*s))
        assert abs(star[0]-expected) < 1e-12 and star[0] >= 1/8
        print("N", n, "match and star positive", match[0], star[0], "star max", star[2])
    # The placement is internal to the signs and verifier. Slightly more
    # than one eighth of the partners are eligible on the exceptional row.
    k = 20
    n = 4**k
    r = Random(5656).getrandbits(2*k)
    d = (n-1)//3
    f = lambda i: entry(k, i, r ^ d)
    g = lambda j: entry(k, r, j)
    # Fix the last pair of partner bits, and insist on a positive mask.
    test = lambda i, j: i == r and (i ^ j) & 3 == 1 and f(i) == g(j) == 1
    for transpose in (False, True):
        check = (lambda i, j: test(j, i)) if transpose else test
        hit, charges = find(k, g if transpose else f, f if transpose else g, check,
                            Fraction(1, 32), 1, Fraction(1, 20), 5667)
        assert check(*hit) and charges['listed'] and max(charges['f'], charges['g']) < n
        print("chosen", n, "transpose", transpose, "returned", hit, charges, flush=True)

def paired(k, h, allowed):
    """Return signs on one additional four-address factor."""
    return ([2*int(i in allowed)-1 for i in range(4**k) for _ in range(4)],
            [x*c for x in h for c in (1, 1, -1, -1)])


def cost_reverse(k, h, allowed):
    n = 4**k
    f, g = paired(k, h, allowed)
    y = transform(k, h)
    power = sum(y[i]**2 for i in allowed)/n
    # True probability of a measured + and two positive labels.
    positive, hit, max_atom = mass(k+1, f, g, lambda i, j: f[i] == g[j] == 1)
    assert positive+1e-12 >= power/32
    return power, positive, hit, max_atom


def reverse_tests():
    totals = []
    for h, mask in product(product((1, -1), repeat=4), range(16)):
        allowed = {i for i in range(4) if mask >> i & 1}
        p, q, _, _ = cost_reverse(1, h, allowed)
        if p:
            totals.append(q/p)
    print("reverse all 256, nonzero", len(totals), "minimum ratio", min(totals))


def affine_planes():
    """Every two-dimensional affine support in four binary coordinates."""
    k, n = 2, 16
    seen = set()
    for a, b in combinations(range(1, n), 2):
        for t in range(n):
            support = frozenset((t, t ^ a, t ^ b, t ^ a ^ b))
            if support in seen:
                continue
            seen.add(support)
            for r in product((1, -1), repeat=4):
                def oracle(j):
                    z = swap(k, j)
                    w = ((z & a).bit_count() & 1) + 2*((z & b).bit_count() & 1)
                    return phase(k, j)*raw(t, z)*r[w]
                h = tuple(oracle(j) for j in range(n))
                y = transform(k, h)
                assert sum(y[i]**2 for i in support) == n
                yield support, h
    assert len(seen) == 140


def read_bound():
    # Upper bound the ability to solve the paired search by asking only
    # for the projected endpoint in the allowed plane. Repeated padding
    # labels have known signs relative to one original bit.
    queries = [0]*32
    worlds = list(affine_planes())
    assert len(worlds) == len(set(worlds)) == 2240
    ratios = []
    for u, (v, h) in enumerate(worlds):
        for i in range(16):
            if i in v:
                queries[i] |= 1 << u
            if h[i] == 1:
                queries[16+i] |= 1 << u
        if u % 47 == 0:
            p, q, _, _ = cost_reverse(2, h, v)
            assert p == 1
            ratios.append(q)
    @cache
    def value(mask, budget):
        best = max((mask & q).bit_count() for q in queries[:16])
        if budget:
            for q in queries:
                sub = mask & q
                if sub and sub != mask:
                    best = max(best, value(sub, budget-1)+value(mask ^ sub, budget-1))
        return best
    opt = tuple(Fraction(value((1 << len(worlds))-1, q), len(worlds)) for q in range(4))
    assert opt == (Fraction(1, 4), Fraction(9, 20), Fraction(17, 28), Fraction(51, 70))
    print("affine worlds", len(worlds), "padded checks", len(ratios), "minimum", min(ratios),
          "best endpoint through three individual reads", *map(str, opt), flush=True)


def signed(physical):
    n = 6
    def bits(x):
        return tuple(x >> j & 1 for j in range(3))
    for mode in CASES:
        rows = source(n//2, mode)
        first = [r for r in rows if all(v <= 3 for v, _ in r)]
        second = [r for r in rows if all(v > 3 for v, _ in r)]
        f = lambda i: (-1)**bool(bad(first, bits(i)+(0,)*3))
        g = lambda j: (-1)**bool(bad(second, (0,)*3+bits(j)))
        costs = original_scores(rows, mode, n) if physical else None
        def test(i, j):
            z = bits(i)+bits(j)
            return not (costs[z] if costs else bad(rows, z))
        hit, charges = find(2, f, g, test, Fraction(1, 64), 16, Fraction(1, 10), 5685)
        assert (hit is None) == (mode == "none")
        if hit is not None:
            assert test(*hit) and f(hit[0]) == g(hit[1]) == 1
        print("signed", mode, "verified", hit, charges, flush=True)


if __name__ == "__main__":
    shapes()
    reverse_tests()
    read_bound()
    signed("--physical" in sys.argv)
