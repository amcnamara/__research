"""Read a hidden witness in one Walsh layer from classical probe sampler laws."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import sqrt


def bit_parity(a):
    return a.bit_count() % 2


def source_law(n, word, noise):
    """Keep all 2n data bits and the shared check bit, dropping private r."""
    size = 1 << n
    outcomes = range(size)
    law = Counter()
    base = F(1, size**2)
    for s in outcomes:
        for r in outcomes:
            # For a hidden one the right label identifies r+s; for a zero the left identifies r.
            delta = r ^ s
            factors = []
            for i in range(n):
                left = r >> i & 1
                right = delta >> i & 1
                # A revealed bit has flip probability noise. An erased label is
                # biased even with zero noise and may weakly retain its input.
                reveal = lambda bit: noise if bit == 0 else 1-noise
                erase = lambda bit: F(1, 4) + noise*bit
                a,b = ((erase(left), reveal(right)) if word >> i & 1
                       else (reveal(left), erase(right)))
                factors.append(((1-a)*(1-b), (1-a)*b, a*(1-b), a*b))
            for digits in product(range(4), repeat=n):
                mass = base
                for i, digit in enumerate(digits):
                    mass *= factors[i][digit]
                if mass:
                    law[s, bit_parity(r), digits] += mass
    assert sum(law.values()) == 1
    return law


def walsh(law, n):
    size = 1 << n
    result = Counter()
    data = {z for s, c, z in law}
    for z in data:
        amplitudes = [(s, c, sqrt(float(law.get((s, c, z), 0))))
                      for s in range(size) for c in (0, 1)]
        for x in range(size):
            for flag in (0, 1):
                value = sum((-1)**(bit_parity(s & x) ^ (c * flag))*a for s,c,a in amplitudes)
                result[x,flag] += value**2/(2*size)
    assert abs(sum(result.values())-1) < 1e-10
    return result


def check(n, word):
    size = 1 << n
    ideal = source_law(n, word, F(0))
    ideal_readout = walsh(ideal, n)
    assert abs(ideal_readout[0,0]-0.5) < 1e-10
    assert abs(ideal_readout[word,1]-0.5) < 1e-10
    rows = {}
    data_law = Counter()
    by_label = {}
    for (s,c,z),p in ideal.items():
        tag = c ^ bit_parity(s & word)
        assert rows.setdefault(z, tag) == tag
        data_law[z] += p
        by_label.setdefault(z, []).append((s, c, p))
    # Retaining any common label yields perfectly uniform equations.
    equations = Counter()
    for samples in by_label.values():
        for s, c, p in samples:
            for other_s, other_c, other_p in samples:
                equations[s ^ other_s, c ^ other_c] += p*other_p
    mass = sum(p*p for p in data_law.values())
    assert all(equations[u,bit_parity(u&word)] == mass/size for u in range(size))
    noise = F(1, 4096)
    actual = source_law(n, word, noise)
    tv = sum(abs(ideal[k]-actual[k]) for k in ideal.keys() | actual.keys())/2
    # Coupling each changed output to its noiseless draw is a direct TV bound here.
    assert tv <= 2*n*noise
    sample = walsh(actual, n)
    delta = sum(abs(ideal_readout[k]-sample[k]) for k in ideal_readout.keys()|sample.keys())/2
    assert delta <= sqrt(2*float(tv)) + 1e-12
    assert sample[word,1] >= 0.375
    return len(data_law), sample[word,1]


if __name__ == '__main__':
    results = [check(n, w) for n in range(1,4) for w in range(1 << n)]
    print("Hidden words, exact data-orientation rows and least noisy joint success:",
          len(results), sum(x[0] for x in results), min(x[1] for x in results))
