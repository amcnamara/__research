"""Exhaustive native isolation, coherent bit probes and OR character controls."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def parity(x):
    return x.bit_count() % 2


def affine_hashes(n, width):
    points = list(range(1 << n))
    for rows in product(range(1 << n), repeat=width):
        homogeneous = [sum(parity(row & x) << j for j, row in enumerate(rows)) for x in points]
        for target in range(1 << width):
            yield sum(1 << x for x, value in enumerate(homogeneous) if value == target)


def isolation(n):
    size = 1 << n
    counts = {j: Counter(affine_hashes(n, j)) for j in range(1, n+2)}
    checked = 0
    for words in range(1, 1 << size):
        k = words.bit_count()
        j = (k-1).bit_length()+1
        total = sum(counts[j].values())
        distribution = Counter()
        for fiber, multiplicity in counts[j].items():
            distribution[(fiber & words).bit_count()] += multiplicity
        mu = F(k, 1 << j)
        assert F(sum(x*c for x, c in distribution.items()), total) == mu
        assert F(sum(x*(x-1)*c for x, c in distribution.items()), total) == F(k*(k-1), 1 << (2*j))
        assert F(distribution[1], total) >= mu-mu*mu >= F(3, 16)
        checked += 1
    return checked


def probe(law0_roots, law1_roots):
    minus = sum((x-y)**2 for x, y in zip(law0_roots, law1_roots))/4
    affinity = sum(x*y for x, y in zip(law0_roots, law1_roots))
    assert minus == (1-affinity)/2
    tv = sum(abs(x*x-y*y) for x, y in zip(law0_roots, law1_roots))/2
    assert 1-tv <= affinity and affinity**2 <= 1-tv*tv
    return minus


def readout():
    # Pythagorean triples provide normalized rational amplitudes near both limits.
    close0 = (F(1), F(0))
    close1 = (F(399,401), F(40,401))
    far1 = tuple(reversed(close1))
    p0 = probe(close0, close1)
    p1 = probe(close0, far1)
    repeats = 12
    p_err = (1-(1-p0)**repeats, (1-p1)**repeats)
    checked = 0
    for word in range(8):
        law = {}
        for output in range(8):
            prob = F(1)
            for i in range(3):
                e = p_err[word >> i & 1]
                prob *= e if (output ^ word) >> i & 1 else 1-e
            law[output] = prob
        assert sum(law.values()) == 1
        assert law[word] >= 1 - 3*max(p_err)
        for predicate in range(256):
            if not predicate >> word & 1:
                continue
            raw_loss = sum(p for w, p in law.items() if not (predicate >> w & 1))
            assert raw_loss <= 3 * max(p_err)
            checked += 1
    return checked


def or_characters():
    checked = 0
    for r in range(1, 8):
        # Integer numerators in the normalized binary Walsh basis.
        size = 1 << r
        coeff = [2-size]+[2]*(size-1)
        assert sum(map(abs, coeff)) <= 3 * size
        for z in range(size):
            assert sum(c * (-1)**parity(u & z) for u, c in enumerate(coeff)) == size*(1 if z == 0 else -1)
            checked += 1
    return checked


if __name__ == '__main__':
    print("Exact finite isolation controls:", isolation(2)+isolation(3))
    print("Isolated native word and satisfying-predicate tests:", readout())
    print("Large OR signed-character controls:", or_characters())
