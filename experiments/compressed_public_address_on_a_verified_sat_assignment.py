"""Compute actual half-chain address rows without iterating through the physical print.

Number guards first, then source sites in sorted order, a fresh marked input,
two padding sites and the canonical split wires. The clause and variable
records use the order in gate_space. Inputs are only signed triples and a sign.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product

from local_prime_equations_for_a_first_public_prism_pair import read
from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters


def repeated(field, x, stride, n):
    """Return the multiplier and series for n copies of (1, 0, ..., 0)."""
    step, power, series = 1, 1, 0
    for _ in range(stride):
        step = field.mul(step, x)
    unit = 1
    while n:
        if n & 1:
            series ^= field.mul(power, unit)
            power = field.mul(power, step)
        unit ^= field.mul(unit, step)
        step = field.mul(step, step)
        n //= 2
    return power, series


def record(row, assignment):
    actual = 0
    excluded = 0
    for i in sorted(map(abs, row)):
        actual = 2*actual + assignment[i]
        excluded = 2*excluded + int(-i in row)
    if actual == excluded:
        raise ValueError("invalid selection")
    i = actual - int(actual > excluded)
    return bytes(i) + b"\1" + bytes(6-i)


def proposal(clauses, sign, *, integral=False):
    if sign not in (0, 1):
        raise ValueError("public mark")
    clauses = tuple(map(tuple, clauses))
    ans = read(clauses, integral=integral)
    if ans is None:
        return None
    return Selector(ans, clauses, sign)


class Selector:
    def __init__(self, assignment, clauses, sign, *, q=820):
        # All gate and color bits of the fixed q+1 pigeon subsystem are zero.
        # Its rows then choose the first of the seven records.
        if q < 2:
            raise ValueError("pigeon palette")
        self.prefix_sites = 4 + (q+1)*(2*q-1)
        self.prefix_rows = 7 + (q+1)*(4*q-2) + (q+1)*q*q//2
        number = {old: j for j, old in enumerate(sorted(assignment), self.prefix_sites+1)}
        signed = [tuple(number[abs(l)]*(1 if l > 0 else -1) for l in row)
                  for row in clauses]
        y = self.prefix_sites + len(number) + 1
        signed.extend((y if sign else -y, x*(y+1), z*(y+2))
                      for x, z in product((1, -1), repeat=2))
        word = {number[i]: v for i, v in assignment.items()}
        word.update({1: 0, y: sign, y+1: 0, y+2: 0})
        records = bytearray()
        for j, (a, b, c) in enumerate(signed, y+3):
            word[j] = int(word[abs(a)] != int(a > 0))
            records += record((1, a, j), word)
            records += record((-j, b, c), word)
        self.sites = y+2+len(signed)
        self.rows = self.prefix_rows + 2*len(signed)
        self.labels = 2*self.sites + 7*self.rows
        self.variables = bytes(bit for i in range(self.prefix_sites+1, self.sites+1)
                               for bit in (1-word[i], word[i]))
        self.records = bytes(records)
        self.d, self.m, self.Q, self.B = parameters(self.labels, Fraction(1, 100))

    @lru_cache(maxsize=256)
    def evaluate(self, field, z):
        acc = 0
        for payload, stride, n in ((self.records, 7, self.prefix_rows),
                                   (self.variables, 2, self.prefix_sites)):
            for bit in reversed(payload):
                acc = field.mul(acc, z) ^ bit
            p, s = repeated(field, z, stride, n)
            acc = field.mul(acc, p) ^ s
        return acc

    def dense(self, field, start, direction, t):
        """Pre-final-form value of the d-fold word at this full sampled line."""
        if field.q != self.Q or len(start) != 2*self.d-1:
            raise ValueError("field or line")
        def point(z):
            for i in range(0, 2*self.d-2, 2):
                if not (self.evaluate(field, z[i]) & z[i+1]).bit_count() % 2:
                    return 0
            return self.evaluate(field, z[-1])
        return field.eval([point(z) for z in field.sample(start, direction, self.m)], t)

    def address_rows(self, field, start, direction, t, h):
        """Return the triple and each of two row pairs in its half-chain syndrome.

        Row pairs are the first core ties at x,y and the two stitches crossing
        the split. All other bits in the first address vanish. The public target
        adds exactly the two core check bits in the translated address.
        """
        val = self.dense(field, start, direction, t)
        hs = h, field.rotation(h), field.rotation(field.rotation(h))
        if not 0 < h < field.q or h != min(hs):
            raise ValueError("canonical orbit start")
        a, b, c = ((val & u).bit_count() % 2 for u in hs)
        assert a ^ b == c
        return (a, b, c), (a, b), (b ^ c, a ^ c)

    def first_address(self):
        """Yield the row names of the ones in the first public syndrome.

        A chain is named by the tuple (start, direction, hash, orbit minimum).
        The numbered row order is that of ExactRegular.rows. Its tie at the
        left end is called 'lead', and its stitch at layer k/2-1 'stitch'.
        The public mate has precisely two additional, prescribed core rows.
        """
        field = Field(self.Q)
        dimension = 2*self.d-1
        for line in product(range(self.Q), repeat=2*dimension):
            for t in range(self.Q):
                u, v = line[:dimension], line[dimension:]
                val = self.dense(field, u, v, t)
                for h in range(1, self.Q):
                    g = field.rotation(h)
                    if h < min(g, field.rotation(g)):
                        for j, form in enumerate((h, g)):
                            if (form & val).bit_count() % 2:
                                yield (u, v, t, h), "lead", j
                                yield (u, v, t, h), "stitch", j
