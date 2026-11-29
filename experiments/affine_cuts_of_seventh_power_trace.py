"""The seventh-power trace decision, its affine-cut bounds, and its signed 3-CNF."""

from fractions import Fraction
from functools import cached_property

from gold_mask_proofs import poly_gcd
from gold_subfield_flats import Field
from pinned_gate_sign_cnf import PinnedGateCNF


class SeventhPowerTrace:
    def __init__(self, modulus):
        if type(modulus) is not int or modulus <= 0:
            raise ValueError("expected a positive binary polynomial")
        self.n = modulus.bit_length()-1
        if self.n < 3 or self.n % 3 == 0:
            raise ValueError("use an extension degree >=3 not divisible by three")
        self.field = Field(self.n, modulus)
        test = 2
        for step in range(1, self.n+1):
            test = self.field.mul(test, test)
            if step <= self.n//2 and poly_gcd(test ^ 2, modulus) != 1:
                raise ValueError("the binary modulus is reducible")
        if test != 2:
            raise ValueError("the binary modulus is reducible")
        self.trace_mask = sum(self.field.trace(1 << i) << i for i in range(self.n))
        self.inverse_exponent = pow(7, -1, self.field.q-1)

    @classmethod
    def cyclotomic(cls, level):
        if type(level) is not int or level < 0:
            raise ValueError("expected a nonnegative cyclotomic level")
        k = 5**level
        return cls(sum(1 << (j*k) for j in range(5)))

    def recode(self, word):
        if type(word) is not int or not 0 <= word < self.field.q:
            raise ValueError("word lies outside the field")
        return self.field.power(word, 7)

    def invert(self, word):
        if type(word) is not int or not 0 <= word < self.field.q:
            raise ValueError("word lies outside the field")
        return self.field.power(word, self.inverse_exponent)

    def decision(self, word):
        return (self.recode(word) & self.trace_mask).bit_count() % 2

    def fourth_power_polar(self, a, b):
        """The fourth power of the trace-pairing coefficient of the second derivative."""
        mul = self.field.mul
        def squares(x):
            values = [x]
            for _ in range(4):
                values.append(mul(values[-1], values[-1]))
            return values
        a1, a2, _, a8, a16 = squares(a)
        b1, b2, _, b8, b16 = squares(b)
        return mul(a8, b16) ^ mul(a16 ^ a2, b8) ^ mul(a8 ^ a1, b2) ^ mul(a2, b1)

    @cached_property
    def monomials(self):
        """Produce the Boolean cubic by multiplication in the polynomial basis."""
        traces = []
        v = 1
        for _ in range(7*(self.n-1)+1):
            traces.append((v & self.trace_mask).bit_count() % 2)
            v = self.field.mul(v, 2)
        support = set()
        for i in range(self.n):
            for j in range(self.n):
                for k in range(self.n):
                    if traces[i+2*j+4*k]:
                        support.symmetric_difference_update(((1 << i) | (1 << j) | (1 << k),))
        return tuple(sorted(support))

    def signed_instance(self, word):
        circuit = PinnedGateCNF(self.n, word)
        terms = []
        for mask in self.monomials:
            sites = []
            while mask:
                bit = mask & -mask
                sites.append(bit.bit_length())
                mask ^= bit
            term = sites[0]
            for site in sites[1:]:
                term = circuit.conjunction(term, site)
            terms.append(term)
        circuit.require_true(circuit.parity(terms))
        return circuit.finish()


def purity_bound(n, codimension, left):
    """Bound the normalized fourth singular moment after independent affine pins."""
    right = n-codimension-left
    if min(codimension, left, right) < 0:
        raise ValueError("inconsistent dimensions")
    small, large = sorted((left, right))
    zero = Fraction(1, 1 << small)
    return zero+(1-zero)*min(1, Fraction(1 << (codimension+3), 1 << large))


def quadratic_pair_basis(n, evaluate):
    """Return a paired symplectic basis and its pair count for a supplied quadratic decision."""
    constant = evaluate(0)
    def polar(a, b):
        return constant ^ evaluate(a) ^ evaluate(b) ^ evaluate(a ^ b)
    remaining = [1 << i for i in range(n)]
    pairs = []
    while remaining:
        hit = next(((a, b) for j, a in enumerate(remaining) for b in remaining[j+1:]
                    if polar(a, b)), None)
        if hit is None:
            break
        a, b = hit
        pairs.extend((a, b))
        remaining = [z ^ (a if polar(b, z) else 0) ^ (b if polar(a, z) else 0)
                     for z in remaining if z not in (a, b)]
    return tuple(pairs+remaining), len(pairs)//2
