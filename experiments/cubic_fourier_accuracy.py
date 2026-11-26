"""Count affine fibers and independently evaluate cubic Fourier moments."""

from collections import Counter
from fractions import Fraction
from random import Random


def parity(word):
    return word.bit_count() & 1


def walsh(values):
    data = values.copy()
    stride = 1
    while stride < len(data):
        for offset in range(0, len(data), 2 * stride):
            for j in range(offset, offset + stride):
                left, right = data[j], data[j + stride]
                data[j], data[j + stride] = left + right, left - right
        stride *= 2
    return data


def phase_fourth(bits):
    values = [1 - 2*b for b in bits]
    return Fraction(sum(z**4 for z in walsh(values)), len(values)**4)


def instance(m, r, equations, check_walsh):
    n = m + r * (m + 2)
    domain = 1 << n
    tags = []
    good = 0
    zero_pencil_labels = 0
    for word in range(domain):
        w = word & ((1 << m) - 1)
        d = (w << 1) | 1
        forms = [sum(parity(coef & d) << j for j, coef in enumerate(row))
                 for row in equations]
        ok = all(not parity(line & d) for line in forms)
        if word < 1 << m:
            good += ok
        extra = word >> m
        tag = w
        shift = m
        for _ in range(r):
            t = extra & 1
            z = (extra >> 1) & ((1 << (m + 1)) - 1)
            extra >>= m + 2
            tag |= (z ^ (d if t else 0)) << shift
            shift += m+1
            for line in forms:
                tag |= parity(line & z) << shift
                shift += 1
        tags.append(tag)
        zero_pencil_labels += int(tag == w)
    sizes = Counter(tags)
    assert all(size in (1, 1 << r) for size in sizes.values())
    assert sum(size for size in sizes.values() if size > 1) == good * (1 << (n-m))
    assert zero_pencil_labels == (1 << m) + ((1 << r)-1) * good
    formula = (1 + Fraction(((1 << (2*r))-1)*good, 1 << m)) / domain**2
    assert Fraction(sum(s**3 for s in sizes.values()), domain**3) == formula
    if check_walsh:
        bits = [parity(u & tag) for u in range(1 << shift) for tag in tags]
        assert phase_fourth(bits) == formula
    return good


def radical_checks(rng):
    total = 0
    for n in (3, 4, 5, 6):
        size = 1 << n
        for _ in range(10):
            terms = [word for word in range(size) if word.bit_count() <= 3 and rng.randrange(2)]
            bits = [sum((x & z) == z for z in terms) % 2 for x in range(size)]
            count = 0
            for a in range(size):
                der = [bits[x] ^ bits[x ^ a] for x in range(size)]
                radical = [z for z in range(size) if all(
                    der[z ^ (1 << j)] ^ der[z] == der[1 << j] ^ der[0] for j in range(n))]
                if all(der[z] == der[0] for z in radical):
                    count += len(radical)
            assert Fraction(count, size**2) == phase_fourth(bits)
            total += 1
    return total


if __name__ == "__main__":
    rng = Random(23481)
    inputs = 0
    full = 0
    counts = set()
    for m, r, e, reps in ((1, 1, 2, 15), (2, 1, 1, 12), (2, 2, 2, 8), (3, 2, 3, 4)):
        for i in range(reps):
            eqs = [[rng.randrange(1 << (m+1)) for _ in range(m+1)] for _ in range(e)]
            check_walsh = r == 1 and i < 6
            counts.add(instance(m, r, eqs, check_walsh))
            inputs += 1
            full += check_walsh
    print("affine-fiber instances, full phase transforms, distinct exact solution counts",
          inputs, full, sorted(counts))
    print("independent radical-count comparisons", radical_checks(rng))
