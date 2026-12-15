"""A conditional reader using an affine cut and a local Boolean correction.

Every witness bit, including each intermediate product, has a position in
a proper CNF. The tag consists of the solutions of a row system selected
by hidden parities. No input solution enters the signed pulse.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, parity
from recovering_a_witness_from_an_unsigned_public_duration import (
    gl,
    ok,
    parity_gate,
    product_gate,
    support,
)
from separating_two_public_words_by_one_affine_response import Row
from testing_the_rank_profile_of_a_signed_power_mask import rank


@dataclass(frozen=True)
class Cut:
    """The positions in nonlinear are zero-based. An offset is in table."""

    linear: int
    nonlinear: tuple[int, ...]
    table: int

    def __call__(self, value):
        i = sum((value >> j & 1) << s for s, j in enumerate(self.nonlinear))
        return parity(self.linear & value) ^ (self.table >> i & 1)


def read_cut(f, n, h):
    """Read an implicit promised cut. Always return a cut in the class.

    The nonconstant coefficients are finite differences at zero, over the
    binary field. Unpromised functions can yield arbitrary pulse values.
    """

    @lru_cache(None)
    def term(m):
        value = f(m) & 1
        s = m
        while s:
            s = (s - 1) & m
            value ^= term(s)
        return value

    linear = sum((1 << i) for i in range(n) if term(1 << i))
    terms = [0] if term(0) else []
    mask = 0
    for count in range(2, h + 1):
        for js in combinations(range(n), count):
            m = sum(1 << j for j in js)
            if term(m):
                mask |= m
                if mask.bit_count() > h:
                    return Cut(0, (), 0)
                terms.append(m)
    idx = tuple(support(mask))
    table = 0
    for y in range(1 << len(idx)):
        assignment = sum(1 << idx[i] for i in support(y))
        table |= (sum(assignment & m == m for m in terms) & 1) << y
    return Cut(linear, idx, table)


def image(field, coeff, z):
    out = coeff[-1]
    for a in reversed(coeff[:-1]):
        out = field.mul(z, out) ^ a
    return out


def pair_of_tags(k, block):
    row = [(v & ((1 << k) - 1), v >> k) for v in block]
    if rank(m for m, _ in row) != k - 1:
        return ()
    pair = tuple(y for y in range(1 << k) if all(parity(m & y) == b for m, b in row))
    assert len(pair) == 2
    return pair


class Lines:
    """Coefficients are pinned at a fixed number of names in fixed order.

    Generator circuits have separate wires per output row. Coordinates in
    the proper clauses are one-based. The two tag words share all raw,
    prefix and generator-only names.
    """

    def __init__(self, n, clauses, rows, table):
        self.n = n
        self.rows = tuple(rows)
        self.table = tuple(map(tuple, table))
        m = len(rows)
        self.k = k = m - 1
        self.field = field = Alphabet(m)
        assert n >= 3 and m == field.degree and k >= 2
        assert len(table) == k - 1 and len({len(row) for row in table}) == 1
        self.size = n + k
        self.ops = []
        out = set(clauses)

        def gate(names, kind="xor", c=0):
            assert len(set(names)) == len(names)
            self.size += 1
            a = self.size
            if kind == "and":
                out.update(product_gate(a, *names, a))
            else:
                out.update(parity_gate([*names, a], c, a))
            self.ops.append((sum(1 << (i - 1) for i in names), kind, c))
            return a

        def fixed(b):
            return gate([], c=b)

        def vector(d):
            return [fixed((d >> i) & 1) for i in range(m)]

        self.launch = {}
        self.zpins = []
        for j, row in enumerate(rows):
            before = self.size
            h = fixed(row & 1)
            for i in range(n):
                p = gate([i + 1, fixed((row >> (i + 1)) & 1)], "and")
                h = gate([h, p])
            self.zpins.append(h)
            for i in range(before, self.size):
                self.launch[i] = j
        self.split = len(self.ops)

        def times(a, b):
            p = [fixed(0) for _ in range(m)]
            for i, v in enumerate(a):
                for j, w in enumerate(b):
                    r = gate([v, w], "and")
                    for t in support(field.mul(1 << i, 1 << j)):
                        p[t] = gate([p[t], r])
            return p

        self.scopes = []
        self.coefficients = []
        for row in table:
            start = self.size
            a = vector(row[-1])
            for b in reversed(row[:-1]):
                a = [
                    gate([v, w])
                    for v, w in zip(times(a, self.zpins), vector(b), strict=True)
                ]
            self.coefficients.append(a)
            p = fixed(0)
            for j in range(k):
                v = gate([n + j + 1, a[j]], "and")
                p = gate([p, v])
            out.update(parity_gate([p, a[k]], 0, self.size))
            self.scopes.append((start, self.size))
        self.clauses = tuple(sorted(out))
        assert all(len(row) == len({abs(i) for i in row}) == 3 for row in self.clauses)

    def challenge(self, x):
        return sum(parity((2 * x + 1) & r) << j for j, r in enumerate(self.rows))

    def outputs(self, z):
        return tuple(image(self.field, row, z) for row in self.table)

    def extend(self, x, y, *, emulate=None):
        w = x | (y << self.n)
        for j, (mask, kind, c) in enumerate(self.ops):
            if emulate is not None and j == self.split:
                # Only values in S, plus the z pins, are needed on a
                # fictitious common prefix. No access to a true x.
                z, S, guess = emulate
                w &= ((1 << self.k) - 1) << self.n
                w |= sum(1 << S[i] for i in support(guess))
                for i, pin in enumerate(self.zpins):
                    w &= ~(1 << (pin - 1))
                    w |= ((z >> i) & 1) << (pin - 1)
            v = (w & mask == mask) if kind == "and" else parity(w & mask) ^ c
            w |= int(v) << (self.n + self.k + j)
        return w

    def observed(self, cut):
        return tuple(i for i in cut.nonlinear if i < self.n or i in self.launch)

    def signed(self, z, cut, S, guess):
        tags = pair_of_tags(self.k, self.outputs(z))
        if not tags:
            return 0
        u, v = (self.extend(0, y, emulate=(z, S, guess)) for y in tags)
        return 1 - 2 * (cut(u) ^ cut(v))


def decoder(n, clauses, rows, table, index, other_z, S, guess, propose, gain, rng):
    """One list on guessed common positions. Try all polynomially many guesses.

    The caller supplies a total capped cut proposal on proper clauses.
    No oracle access to the promised population or recognition of it.
    """
    assert (other_z >> index & 1) == 0

    @lru_cache(maxsize=16)
    def fixed_body(r):
        current = list(rows)
        current[index] = r
        return Lines(n, clauses, current, table)

    def pulse(r):
        body = fixed_body(r)
        cut = propose(body.size, body.clauses, rng)
        if S != body.observed(cut) or any(body.launch.get(i) == index for i in S):
            return 0
        v = body.signed(other_z, cut, S, guess)
        w = body.signed(other_z | (1 << index), cut, S, guess)
        return Fraction(v - w, 2)

    modes = gl(Row(n + 1), pulse, gain, rng)
    return next((u >> 1 for u in sorted(modes) if u & 1 and ok(clauses, u >> 1)), None)
