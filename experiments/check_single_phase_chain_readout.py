"""Exact controls for the one-phase bound. Run with Python 3.11 or later.

Two rows, two slots (0 and 1). The three binary coefficients index the
normalized labels 1, 3, 5 and 7. No supplied witness enters a circuit.
"""

from fractions import Fraction as F
from itertools import combinations, product


LABELS = (1, 3, 5, 7)


def multiply(a, b, modulus):
    q = 1 << (modulus.bit_length() - 1)
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a >= q:
            a ^= modulus
        b >>= 1
    return value


def evaluations(q, modulus):
    assert q == 1 << (modulus.bit_length() - 1)
    table = {}
    for a in range(q):
        power = a
        square = multiply(a, a, modulus)
        # Exponents 1, 3, 5 are the two-slot padded exponents.
        terms = []
        for _ in range(3):
            terms.append(power)
            power = multiply(power, square, modulus)
        table[a] = [0]
        for t in terms:
            table[a] += [b ^ t for b in table[a]]
    # Every nonzero element acts bijectively. This also checks the modulus.
    for a in range(1, q):
        assert len({multiply(a, x, modulus) for x in range(q)}) == q
    return table


def transform(values):
    out = list(values)
    width = 1
    while width < len(out):
        for j in range(0, len(out), 2 * width):
            for i in range(j, j + width):
                a, b = out[i], out[i + width]
                out[i], out[i + width] = a + b, a - b
        width *= 2
    return out


def moments(q, table):
    """All products of the four signs, summing the two forms analytically."""
    mu = {}
    for mask in range(16):
        labels = [x for i, x in enumerate(LABELS) if mask >> i & 1]
        sums = [0]
        for x in labels:
            sums += [y ^ x for y in sums]
        # A uniform point and form give a vector of label bits with this
        # Walsh transform. Inverting gives its ordinary distribution.
        r = [F(sum(row[z] == 0 for row in table.values()), q) for z in sums]
        p = [x / len(r) for x in transform(r)]
        assert sum(p) == 1 and min(p) >= 0
        both = sum(x * y for x, y in zip(p, r))
        # At last form h=0 both terminal slots vanish. Otherwise the
        # second functional h(xi ·) is fresh uniform (including zero).
        # The front forms and the two points in either row are independent.
        mu[mask] = F(1, q) + (both - F(1, q)) * both
    assert mu[0] == 1
    return mu


def enumerate_addresses(q, modulus, table):
    """Direct circuit sign products, including zero slopes, forms and hash."""
    histogram = [0] * 16
    for a, h, b, k, z, t, xi, u in product(range(q), repeat=8):
        result = 0
        for i, x in enumerate(LABELS):
            first = (h & table[a][x]).bit_count() & (u & table[z][x]).bit_count()
            last = multiply(xi, table[z ^ t][x], modulus)
            second = ((h ^ k) & table[a ^ b][x]).bit_count() & (u & last).bit_count()
            result |= ((first ^ second) & 1) << i
        histogram[result] += 1
    return {i: F(x, q ** 8) for i, x in enumerate(transform(histogram))}


def check(q, modulus):
    table = evaluations(q, modulus)
    mu = moments(q, table)
    if q == 4:
        assert mu == enumerate_addresses(q, modulus, table)
    # E[sign(v) product] vs an independent replacement for v.
    delta = F(2 * 5 + 1, q)
    worst = F(0)
    for i in range(4):
        v = 1 << i
        omega = (1 - mu[v]) / 2
        assert omega > 0
        def change(xy):
            return (mu[v] * mu[xy] - mu[v ^ xy]) / (2 * omega)
        others = [1 << j for j in range(4) if i != j]
        for x, y in combinations(others, 2):
            for t in (0, x, y, x ^ y):
                assert abs(mu[v ^ t] - F(1, 4) * mu[t]) <= delta
                assert abs(change(t)) <= delta / omega
                worst = max(worst, abs(change(t)))
        # Return to the prepared uniform state after the phase.
        gap = sum(change(x ^ y) for x in others for y in others) / 9
        assert abs(gap) <= delta / omega
        # Uniform on all four labels. Measure the X observable on either bit.
        gaps = [sum(change((1 << j) ^ (1 << (j ^ bit))) for j in range(4)) / 8
                for bit in (1, 2)]
        if i == 1:
            print(q, "target", LABELS[i], "mass", omega, "echo without target", gap,
                  "X bit changes", *gaps)
            if q == 1024:
                # Independent signs of mean 1/4 would give -5/64 because
                # one of the two unordered pairs includes the target.
                assert gaps[0] != gaps[1]
                assert max(abs(z + F(5, 64)) for z in gaps) < F(1, 512)
                assert abs(gap) < F(1, 1024)
    print(q, "largest off-target pair change", worst)


def scale():
    """Arithmetic only. No full-size score or address is supplied."""
    d, m, step, length, g = 20, 649, 1024, 1024, F(1, 16)
    k = step * length
    b = F(63, 128)
    omega = m * b**19 * F(63, 64)**2 / (2 * (1 + F(m-1, 2**19)))
    q = 4
    while True:
        rho = 2 * omega * g / d - F(2 + sum(step * j - 1 for j in range(1, length+1)), q)
        if q >= 64 * k and rho > 0 and q * rho**2 >= 64*k:
            break
        q *= 4
    budget = F(d*(k-1)+m-1, q) / omega
    assert 2**10 * budget < g/2
    print("field bits", q.bit_length()-1, "rho", float(rho),
          "20-bit cone bound", float(2**10 * budget), "minimum mass", float(g*g/16))


if __name__ == "__main__":
    for size, poly in ((4, 7), (64, 67), (1024, 1033)):
        check(size, poly)
    scale()
