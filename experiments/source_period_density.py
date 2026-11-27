"""Exact finite controls for list extraction and classical Fourier prefix estimates."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


def xor_sum(values):
    result = 0
    for value in values:
        result ^= value
    return result


def parity(x):
    return x.bit_count() % 2


def rows(f):
    # Trace out the entire classical value register after its reversible evaluation.
    nwords = len(f)
    distribution = {}
    for z in range(nwords):
        amplitudes = Counter()
        for x, label in enumerate(f):
            amplitudes[label] += (-1)**parity(z & x)
        distribution[z] = Q(sum(a*a for a in amplitudes.values()), nwords*nwords)
    assert sum(distribution.values()) == 1
    return distribution


def check_small():
    functions = [[parity(x & seed) ^ int((x & (seed//8)) == (seed//8)) for x in range(8)]
                 for seed in range(32)]
    functions += [[((x*x+3*x+seed) ^ (x << (seed % 3))) % (seed % 5+2)
                   for x in range(8)] for seed in range(12)]
    prefixes, bounds = 0, 0
    for i, f in enumerate(functions):
        law = rows(f)
        c = [Q(sum(f[x] == f[x ^ h] for x in range(8)), 8) for h in range(8)]
        slice_base = i % 8
        space = {slice_base ^ 1, slice_base ^ 6, slice_base ^ 7, slice_base}
        good = {s for s in space if (s+i) % 3 != 0}
        p = [(1+x)/2 for x in c]
        for basis in ((1, 2, 4), (5, 3)):
            for j in range(len(basis)+1):
                for prefix in range(1 << j):
                    prob = sum(q for z, q in law.items()
                               if sum(parity(z & b) << k for k, b in enumerate(basis[:j])) == prefix)
                    directly = sum((-1)**parity(l & prefix) *
                                   c[xor_sum(b for k, b in enumerate(basis[:j]) if l >> k & 1)]
                                   for l in range(1 << j)) / (1 << j)
                    assert prob == directly
                    prefixes += 1
        support = [z for z, q in law.items() if q]
        for trials in (1, 2, 3):
            success = Q(0)
            gr = Q(0)
            for zs in product(support, repeat=trials):
                survivors = {s for s in space if all(parity(s & z) == 0 for z in zs)}
                g, r = len(good & survivors), len(survivors)
                mass = Q(1)
                for z in zs:
                    mass *= law[z]
                if r:
                    success += mass * g/r
                gr += mass * g*r
            s1 = sum(p[s]**trials for s in good)
            s2 = sum(((1+c[s]+c[r]+c[s ^ r])/4)**trials for s in good for r in space)
            assert s2 == gr and success*s2 >= s1**2
            bounds += 1
    return prefixes, bounds


def hidden_shift():
    cases = 0
    # Input bits comprise three quotient bits, two ignored bits and a coset bit.
    n = 6
    h = 3
    perm = (3, 5, 0, 4, 1, 6, 7, 2)
    for secret in range(8):
        f = [perm[(x & 7) ^ (secret if x >> 5 else 0)] for x in range(1 << n)]
        law = rows(f)
        assert set(law.values()) == {Q(0), Q(1, 1 << h)}
        slice_ = range(32, 64)
        verified = [s for s in slice_ if (s & 7) == secret and not s & 8]
        ps = [sum(q for z, q in law.items() if parity(s & z) == 0) for s in slice_]
        assert sum(v == 1 for v in ps) == 4
        for t in range(1, 9):
            lower = Q(len(verified), 1)/sum(v**t for v in ps)
            assert lower == 1/(2*(1 + 7*Q(1, 2)**t))
            if t >= h:
                assert lower >= Q(1, 4)
            cases += 1
    return cases


def flat_union_checks():
    n=3
    flats = {frozenset({i}) for i in range(1 << n)}
    for a in range(1 << n):
        for h in range(1, 1 << n):
            flats.add(frozenset((a, a ^ h)))
            for k in range(1, 1 << n):
                flats.add(frozenset((a, a ^ h, a ^ k, a ^ h ^ k)))
    cases=0
    ordered=sorted(flats, key=lambda f: (len(f), sorted(f)))
    for i, left in enumerate(ordered):
        for right in ordered[:i]:
            if left & right:
                continue
            parts=(left, right)
            fiber=left | right
            mass=Q(0)
            prop=Q(0)
            for z in range(1 << n):
                direct=sum((-1)**parity(x & z) for x in fiber)
                terms=[len(part)*(-1)**parity(min(part) & z)
                       if all(not parity((x ^ min(part)) & z) for x in part) else 0
                       for part in parts]
                assert sum(terms) == direct
                prob=Q(direct**2, len(fiber) << n)
                proposal=Q(sum(v*v for v in terms), len(fiber) << n)
                assert prob <= len(parts)*proposal
                mass += prob
                prop += proposal
            assert mass == prop == 1
            cases+=1
    return cases


if __name__ == '__main__':
    print('prefix probabilities and exact two-shift comparisons', check_small())
    print('mixed affine-fiber proposal checks', flat_union_checks())
    print('hidden-shift density bounds with invalid exact periods', hidden_shift())
