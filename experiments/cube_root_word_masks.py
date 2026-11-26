"""Compare canonical CE word coefficients with off-root field identities."""

from functools import lru_cache
from itertools import combinations
from math import gcd, prod


class Field:
    def __init__(self, modulus):
        self.modulus = modulus
        self.size = 1 << (modulus.bit_length() - 1)

    def mul(self, a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & self.size:
                a ^= self.modulus
        return result

    def power(self, a, k):
        result = 1
        while k:
            if k & 1:
                result = self.mul(result, a)
            a = self.mul(a, a)
            k >>= 1
        return result

    def inv(self, a):
        assert a
        return self.power(a, self.size - 2)


def parity_sum(values):
    result = 0
    for value in values:
        result ^= value
    return result


def legendre(t, p):
    z = pow(t % p, (p - 1) // 2, p)
    assert z in (1, p - 1)
    return int(z != 1)


def epsilon(p):
    assert p % 3
    return int(p % 3 == 2)


@lru_cache(None)
def tag_bit(t, sites):
    bit = epsilon(t)
    for j, p in enumerate(sites):
        if legendre(t, p) ^ epsilon(t):
            bit ^= tag_bit(p, sites[:j] + sites[j + 1:])
    return bit


def word_table(field, alpha, order, sites, tag=1, source_bits=False):
    length = prod(sites) * tag
    assert gcd(length, order) == 1
    powers = [field.power(alpha, e) for e in range(order)]
    assert field.power(alpha, order) == 1 and len(set(powers)) == order
    cofactor = [pow(length // p, -1, p) if source_bits else 1 for p in sites]
    local = [[None if e == 0 else legendre(e * c, p) for e in range(p)]
             for p, c in zip(sites, cofactor)]
    weights = [0] * (1 << len(sites))
    for e in range(length):
        if tag > 1 and e % tag == 0:
            continue
        fixed = wild = 0
        for i, p in enumerate(sites):
            bit = local[i][e % p]
            if bit is None:
                wild |= 1 << i
            else:
                fixed |= bit << i
        sub = wild
        while True:
            weights[fixed | sub] ^= powers[e % order]
            if not sub:
                break
            sub = (sub - 1) & wild
    scale = field.inv(1 ^ powers[length % order])
    return [field.mul(v, scale) for v in weights]


def cube_tests():
    field = Field(0b111)
    words = truths = slopes = 0
    for k in range(4):
        for sites in combinations((7, 23, 31), k):
            base = word_table(field, 2, 3, sites)
            for i, p in enumerate(sites):
                expected = tag_bit(p, sites[:i] + sites[i + 1:])
                for w in range(len(base)):
                    assert base[w] ^ base[w ^ (1 << i)] == expected
                    slopes += 1
            for tag in (5, 11, 13, 17):
                tab = word_table(field, 2, 3, sites, tag, True)
                c = tag_bit(tag, sites)
                assert tab == [c] * len(tab)
                for truth in range(1 << len(tab)):
                    actual = parity_sum(x for w, x in enumerate(tab) if truth >> w & 1)
                    assert actual == c * (truth.bit_count() % 2)
                    truths += 1
                words += len(tab)
            assert tag_bit(-1, sites) == 1
    return words, truths, slopes


def anf(table):
    a = table[:]
    for i in range((len(a) - 1).bit_length()):
        for w in range(len(a)):
            if w >> i & 1:
                a[w] ^= a[w ^ (1 << i)]
    return a


def higher_orders():
    f16 = Field(0b10011)
    a5 = f16.power(2, 3)
    degree_checks = 0
    for tag in (11, 13, 17):
        table = word_table(f16, a5, 5, (7, 23, 31), tag, True)
        assert all(not v or w.bit_count() <= 2 for w, v in enumerate(anf(table)))
        degree_checks += 1

    f64 = Field(0b1000011)
    a9 = f64.power(2, 7)
    transforms = 0
    top = f64.inv(1 ^ a9)
    top = top ^ f64.power(top, 4)
    for n in range(1, 61):
        top = top ^ f64.power(top, 4)
        assert top
        if n <= 2:
            tab = word_table(f64, a9, 9, (31, 103)[:n], 13, True)
            assert parity_sum(tab) == top
            c2 = f64.mul(top, top)
            for truth in range(1 << len(tab)):
                y = [parity_sum(v for w, v in enumerate(tab) if truth >> (w ^ a) & 1)
                     for a in range(len(tab))]
                for a in range(len(tab)):
                    value = parity_sum(f64.mul(v, y[w ^ a]) for w, v in enumerate(tab))
                    assert value == c2 * ((truth >> a) & 1)
                transforms += 1
    return degree_checks, transforms


def jet_tests():
    # q=7,31 both equal one modulo 3. At length two every odd exponent
    # has the same action on 1+z. With no active pins the two equal actions
    # modulo 4 also cancel, giving all four jets in the second case.
    field = Field(0b111)
    checks = 0
    for sites, free, tag, length_jet in [((23,), (7, 31), 5, 2),
                                          ((), (7, 31), 5, 4)]:
        length = prod(sites) * prod(free) * tag
        jets = [[0] * length_jet for _ in range(1 << len(sites))]
        for e in range(length):
            if any(e % q == 0 for q in free + (tag,)):
                continue
            for w, row in enumerate(jets):
                if any(e % p and legendre(e, p) != ((w >> i) & 1)
                       for i, p in enumerate(sites)):
                    continue
                for j in range(length_jet):
                    if (e & j) == j:
                        row[j] ^= field.power(2, (e-j) % 3)
        assert all(v == 0 for row in jets for v in row)
        checks += sum(map(len, jets))
    # The order-seven point is on the grid; 71 and 127 are one modulo seven.
    length = 7 * 71 * 127 * 5
    powers = [1, 2, 4, 3, 6, 7, 5]
    jets = [0] * 8
    for e in range(1, length):
        if gcd(e, length) == 1:
            for j in range(len(jets)):
                if (e & j) == j:
                    jets[j] ^= powers[(e - j) % 7]
    assert not any(jets)
    return checks + len(jets)


if __name__ == '__main__':
    words, truths, slopes = cube_tests()
    degree_checks, transforms = higher_orders()
    jets = jet_tests()
    print(f"{words} actual tagged cube-root words, {truths} truth tables, {slopes} "
          f"untagged slopes; {degree_checks} order-five tables; 60 order-nine "
          f"leading coefficients, {transforms} inverted truth tables, and {jets} vanishing jets.")
