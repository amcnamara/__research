"""Exact small controls for a covariant dual decoder on a two-bit OR bank."""

from fractions import Fraction
from itertools import combinations, product
from math import log2


def bits(word, site):
    return word >> (2 * site) & 3


def block_weight(word, m):
    return sum(bool(bits(word, i)) for i in range(m))


def parity(word):
    return word.bit_count() % 2


def walsh(values):
    result = list(values)
    step = 1
    while step < len(result):
        for offset in range(0, len(result), 2 * step):
            for j in range(offset, offset + step):
                a, b = result[j], result[j + step]
                result[j], result[j + step] = a + b, a - b
        step *= 2
    return result


def span(rows):
    words = [0]
    for row in rows:
        words += [row ^ w for w in words]
    return words


def syndrome(word, rows):
    return sum(parity(word & row) << j for j, row in enumerate(rows))


def check_bank(m, rows, tie_shift=0):
    words = range(4 ** m)
    code = span(rows)
    assert len(code) == len(set(code))
    weight = [block_weight(w, m) for w in words]
    amplitude = [(-1) ** w * 3 ** (m - w) for w in weight]
    temperature = 12 ** m
    probability = [a * a for a in amplitude]
    assert sum(probability) == temperature
    dec = [min(range(len(code)), key=lambda s: (weight[y ^ code[s]], y ^ code[s] ^ tie_shift))
           for y in words]
    for s, shift in enumerate(code):
        assert all(dec[y ^ shift] == dec[y] ^ s for y in words)
    epsilon = Fraction(sum(p for y, p in enumerate(probability) if dec[y]), temperature)
    influences = []
    for i in range(m):
        mask = 3 << (2 * i)
        unstable = sum(p for e, p in enumerate(probability)
                       if len({dec[(e & ~mask) | (q << (2 * i))] for q in range(4)}) > 1)
        influences.append(Fraction(unstable, temperature))
    assert all(v <= 12 * epsilon for v in influences)
    c = log2(3) / 2
    deficit = 0
    for size in range(m + 1):
        for support in combinations(range(m), size):
            mask = sum(3 << (2 * i) for i in support)
            dimension = sum(w & ~mask == 0 for w in code).bit_length() - 1
            assert dimension <= c * size + (2-c) * sum(influences[i] for i in support) + 1e-12
            deficit = max(deficit, dimension - size)
    assert deficit <= sum(max(0, (2-c) * v - (1-c)) for v in influences) + 1e-12
    # Independently maximize transversal size by testing projections of the nullspace.
    kernel = [x for x in words if not syndrome(x, rows)]
    independent = max(sum(j != 2 for j in js) for js in product(range(3), repeat=m)
                      if len({x & sum(1 << (2*i+j) for i,j in enumerate(js) if j != 2)
                              for x in kernel}) == 2 ** sum(j != 2 for j in js))
    assert m - independent == deficit
    denom = len(code) * temperature * len(words)
    worst = 0
    averaged = [0] * m
    for b in range(len(code)):
        signs = [(-1) ** parity(b & s) for s in range(len(code))]
        buffers = [[0] * len(words) for _ in code]
        for s, shift in enumerate(code):
            for e in words:
                y = e ^ shift
                buffers[s ^ dec[y]][y] += signs[s] * amplitude[e]
        powers = [0] * len(words)
        for buf in buffers:
            for x, a in enumerate(walsh(buf)):
                powers[x] += a*a
        assert sum(powers) == denom
        assert all(syndrome(x, rows) == b for x in words if powers[x])
        for i, v in enumerate(influences):
            raw = Fraction(sum(powers[x] for x in words if not bits(x, i)), denom)
            assert raw <= v
            worst = max(worst, raw)
            averaged[i] += raw / len(code)
        characteristic = walsh(powers)
        for t in words:
            overlap = 0
            bounded_sum = Fraction(0)
            for e in words:
                k = dec[e] ^ dec[e ^ t]
                partner = e ^ t ^ code[k]
                assert dec[partner] == dec[e] and (dec[partner] ^ dec[partner ^ t]) == k
                overlap += signs[k] * amplitude[e] * amplitude[partner]
                est = Fraction(2*signs[k]*amplitude[e]*amplitude[partner],
                               probability[e]+probability[partner])
                assert abs(est) <= 1
                bounded_sum += probability[e]*est
            assert bounded_sum == overlap
            assert characteristic[t] * temperature == overlap * denom
        exact_words = sum(weight[x] == m and syndrome(x, rows) == b for x in words)
        clean_rate = sum(Fraction(signs[s], (-3) ** weight[w])
                         for s, w in enumerate(code)) / len(code)
        assert clean_rate == Fraction(exact_words, 3 ** m)
    for i, value in enumerate(averaged):
        expected = Fraction(0)
        for e in words:
            if bits(e, i):
                continue
            labels = [dec[e | (q << (2*i))] for q in range(4)]
            sizes = [labels.count(label) for label in set(labels) if label != labels[0]]
            price = Fraction(sum(sizes)**2 + sum(n*n for n in sizes), 48)
            expected += Fraction(probability[e], 9 * 12**(m-1)) * price
        assert value == expected
        assert influences[i] / 24 <= value <= 3 * influences[i] / 8
    return epsilon, worst, deficit


def cubic_native_control():
    triangles = tuple(combinations(range(4), 3))
    def relative(word):
        result = 0
        for i, (u, v, w) in enumerate(triangles):
            result |= (parity(word & ((1 << u) | (1 << v))) << (2*i))
            result |= (parity(word & ((1 << u) | (1 << w))) << (2*i+1))
        return result
    kernel = {relative(word) for word in range(16)}
    assert len(kernel) == 8 and any(block_weight(x, 4) == 4 for x in kernel)
    dual = [t for t in range(256) if all(parity(t & x) == 0 for x in kernel)]
    assert len(dual) == 32
    dec = [min(dual, key=lambda z: (block_weight(y ^ z, 4), y ^ z)) for y in range(256)]
    sum_influence = 0
    for i in range(4):
        shift = 2*i
        sum_influence += Fraction(sum(9 ** (4-block_weight(e, 4)) for e in range(256)
                                      if len({dec[(e & ~(3 << shift)) | (q << shift)]
                                              for q in range(4)}) > 1), 12**4)
    assert sum_influence >= 4-3/(2-log2(3)/2)
    return sum_influence


def gf4_mul(a, b):
    result = 0
    for _ in range(2):
        if b & 1:
            result ^= a
        a <<= 1
        if a & 4:
            a ^= 7
        b >>= 1
    return result


def finite_concatenation():
    # Outer RS[4,2]; inner repeats a symbol three times. Decode translation-covariantly.
    outer = [(tuple(a ^ gf4_mul(b, x) for x in range(4)), a, b)
             for a, b in product(range(4), repeat=2)]
    assert min(sum(u != v for u, v in zip(w, z))
               for w, _, _ in outer for z, _, _ in outer if w != z) == 3
    inner_counts = [0]*4
    for noise in product(range(4), repeat=3):
        def decode(w):
            return min(range(4), key=lambda a: (sum(a != z for z in w), tuple(a ^ z for z in w)))
        estimate = decode(noise)
        assert all(decode(tuple(z ^ a for z in noise)) == estimate ^ a for a in range(4))
        inner_counts[estimate] += 9 ** noise.count(0)
    def outer_decode(w):
        for z, _, _ in outer:
            if sum(a != b for a, b in zip(z, w)) <= 1:
                return z
        return next(z for z, _, _ in outer if z[:2] == w[:2])
    failures = 0
    for w in product(range(4), repeat=4):
        z = outer_decode(w)
        for h, _, _ in outer:
            assert outer_decode(tuple(a ^ b for a, b in zip(w, h))) == tuple(a ^ b for a, b in zip(z, h))
        if any(z):
            mass = 1
            for j in w:
                mass *= inner_counts[j]
            failures += mass
    return Fraction(failures, 12 ** 12)


if __name__ == '__main__':
    for m, rows, tie in [(3, [21, 42], 0), (3, [13, 41, 48], 7),
                          (2, [1, 2, 4, 8], 0), (3, [6, 24, 48], 21)]:
        eps, worst, deficit = check_bank(m, rows, tie)
        print(f'm={m}, rows={rows}, decoder error={eps}, largest OR error={worst}, Hall deficit={deficit}')
    print('native cubic signed-NAE bank, unshifted signing, sum of influences', cubic_native_control())
    print('RS[4,2] with length-three inners; exact block decoder error', finite_concatenation())
