"""Affine sampling of field-valued tensor slices for a protected SAT sign.

All choices of the line, the polynomial argument and the final form are
output positions of one deterministic binary linear code.
"""

from fractions import Fraction as F
from itertools import product
from math import ceil

from check_protected_offsets_by_full_binary_prism_tensors import residue


def parameters(labels, eps):
    if not isinstance(eps, F) or not 0 < eps <= F(1, 8) or labels < 1:
        raise ValueError("use positive length and rational deficit at most 1/8")
    d = 4
    while True:
        fraction = F(3, 2)**(d-1)*F(63, 128)**d
        m = ceil(1/fraction)
        if F(m, 2**d) <= eps/16:
            break
        d += 1
    q = 4
    while q < max(64*labels, 64*m, 1/eps):
        q *= 4
    return d, m, q, q**(4*d)


def multiply(a, b, poly):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a <<= 1
        b >>= 1
    return residue(v, poly)


class Field:
    def __init__(self, q):
        self.width = q.bit_length()-1
        if q != 1 << self.width or q < 4 or self.width % 2:
            raise ValueError("use a positive power of four")
        self.q = q
        self.modulus = next(f for f in range(q+1, 2*q, 2)
                            if all(residue(f, g)
                                   for g in range(2, 1 << (1+self.width//2))))

    def mul(self, x, y):
        return multiply(x, y, self.modulus)

    def powers(self, x, count):
        a = 1
        for _ in range(count):
            yield a
            a = self.mul(x, a)

    def eval(self, coefficients, t):
        z = 0
        for a in reversed(coefficients):
            z = self.mul(z, t) ^ a
        return z

    def form(self, z, h, length):
        return sum(((h & t).bit_count() & 1) << j
                   for j, t in enumerate(self.powers(z, length)))

    def rotation(self, h):
        out = 0
        for i in range(0, self.width, 2):
            a, b = h >> i & 1, h >> (i+1) & 1
            out |= (b+2*(a ^ b)) << i
        return out

    def sample(self, start, direction, m):
        if not 1 <= m <= self.q or len(start) != len(direction):
            raise ValueError("line dimension or sample count")
        for j in range(m):
            yield tuple(u ^ self.mul(j, v) for u, v in zip(start, direction))

    def word(self, dimension, m, data):
        """Small full binary output. data receives a tuple of field symbols."""
        bits = bytearray()
        for address in product(range(self.q), repeat=2*dimension):
            start, direction = address[:dimension], address[dimension:]
            row = [data(pt) for pt in self.sample(start, direction, m)]
            for t in range(self.q):
                value = self.eval(row, t)
                bits.extend((h & value).bit_count() & 1 for h in range(self.q))
        return bits

    def triples(self, total):
        if total % self.q:
            raise ValueError("need complete fibers")
        for h in range(1, self.q):
            r = self.rotation(h)
            s = self.rotation(r)
            if h < min(r, s):
                for j in range(0, total, self.q):
                    yield j+h, j+r, j+s


def contraction(table, form):
    """Use sorted indices with symmetry, a single occurrence per possible input."""
    result = set()
    for row in table:
        for j in set(row):
            if (form >> j) & 1:
                at = row.index(j)
                child = row[:at]+row[at+1:]
                if child in result:
                    result.remove(child)
                else:
                    result.add(child)
    return result


def symbol(field, length, table, point):
    """Last field evaluation is left unpaired with any binary form."""
    for j in range(0, len(point)-1, 2):
        table = contraction(table, field.form(point[j], point[j+1], length))
    value = 0
    for i, u in enumerate(field.powers(point[-1], length)):
        if (i,) in table:
            value ^= u
    return value


def address(field, length, table, start, direction, m, t, h):
    values = [symbol(field, length, table, z) for z in field.sample(start, direction, m)]
    return (field.eval(values, t) & h).bit_count() & 1
