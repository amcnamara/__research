"""One proper-ternary activation body. All requests only change prefix pins."""
from functools import lru_cache
from math import ceil
from random import Random

from decoding_chart_sketches import Field, vector_sum
from folded_literal_advice import field_product
from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import Certificate, slot


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def parity(x):
    return x.bit_count() & 1


@lru_cache(maxsize=32768)
def tower(n, x, y):
    """Degree a power of two; top bit is always an absolute-trace-one element."""
    if n == 1:
        return x & y
    h = n//2
    a, b = x & ((1 << h)-1), x >> h
    c, d = y & ((1 << h)-1), y >> h
    u, v = tower(h, a, c), tower(h, b, d)
    extra = tower(h, 1 << (h-1), v)
    return (u ^ extra) | ((tower(h, a ^ b, c ^ d) ^ u) << h)


class Inverse:
    def __init__(self, f):
        self.field = f

    def __getitem__(self, i):
        if not i:
            raise ZeroDivisionError
        return self.field.power(i, self.field.q-2)


class Alphabet(Field):
    """The small existing chart decoder with table-free operations."""

    def __init__(self, n):
        self.degree = 3 if n == 3 else 1 << (n-1).bit_length()
        self.q = 1 << self.degree
        self.inverse = Inverse(self)

    def mul(self, a, b):
        if self.degree == 3:
            return field_product(a, b, 0b1011)
        return tower(self.degree, a, b)

    def tag(self, x, t):
        return 1+sum(self.power(x, 2*i+1) << (1+i*self.degree) for i in range(t))

    def unpack(self, z, t):
        """Decode a genuine odd support or decline, then recheck the tag."""
        if not z & 1 or z.bit_length() > 1+t*self.degree:
            return None
        s = [0]*(2*t+1)
        for i in range(1, 2*t+1):
            if i % 2:
                s[i] = (z >> (1+i//2*self.degree)) & (self.q-1)
            else:
                s[i] = self.mul(s[i//2], s[i//2])
        ans = []
        for j in range(t, 0, -1):
            h = [[s[u+v+1] for v in range(j)] for u in range(j)]
            coeff = self.solve(h, s[j+1:2*j+1], unique=True)
            if coeff is not None:
                ans = self.roots(coeff+[1])
                if ans is None or 0 in ans:
                    return None
                break
        if len(ans) % 2 == 0:
            ans.append(0)
        if len(ans) <= t and vector_sum(self.tag(x, t) for x in ans) == z:
            return sorted(ans)
        return None


class HashBody(Certificate):
    """The operands of an address are all history variables.
    The signed triple list for the original SAT input is the only variable body.
    """
    def __init__(self, names, clauses):
        if names < 3:
            raise ValueError
        self.names = names
        self.source = tuple(clauses)
        self.field = Alphabet(names)
        self.t = max(3, names.bit_length()**2-1)
        self.width_bits = (names+1).bit_length()
        self.q = 1 << self.width_bits
        self.D = 1+self.t*self.field.degree
        self.start = 2*self.width_bits+(self.q-1)*(names+1)
        self.prefix = self.start+self.D+1
        self.n = self.mark = self.prefix+1
        self.addr, self.ops, self.banks = [], [], {}
        self.const = self.fresh("true")
        self.requirements = [(self.const,)]
        x = self.guess(1 << names)
        self.old = x
        for row in self.source:
            if (len({abs(i) for i in row}) != 3 or len(row) != 3
                    or any(not 1 <= abs(i) <= names for i in row)):
                raise ValueError
            self.require(*(x[abs(i)-1] if i > 0 else -x[abs(i)-1] for i in row))
        w = self.width_bits
        u = tuple(range(1, 1+w))
        v = tuple(range(1+w, 1+2*w))
        enabled = -self.lt(v, self.constant(4, w))
        for j in range(self.q-1):
            a = 1+2*w+j*(names+1)
            hit = a
            for i in range(names):
                hit = self.xor(hit, self.land(a+1+i, x[i]))
            self.require(-enabled, -self.lt(self.constant(j, w), u), -hit)
        p = self.resize(x, self.field.degree)
        square = self.times(p, p)
        tag = [self.const]
        for i in range(self.t):
            if i:
                p = self.times(p, square)
            tag.extend(p)
        answer = self.prefix
        for i, name in enumerate(tag):
            answer = self.xor(answer, self.land(1+self.start+i, name))
        self.require(-self.mark, answer)
        self.require(self.mark, -answer)
        active = set()
        for row in self.requirements:
            row = set(row)
            if not any(-a in row for a in row):
                active.update(ternary(tuple(row), self.n))
        self.base = frozenset(active)
        assert len({slot(self.n, row) for row in active}) == len(active)

    def times(self, a, b):
        out = [-self.const]*len(a)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                bit = self.land(u, v)
                support = self.field.mul(1 << i, 1 << j)
                for k in range(len(a)):
                    if (support >> k) & 1:
                        out[k] = self.xor(out[k], bit)
        return tuple(out)

    def active(self, _):
        return self.base

    def verified(self, x):
        return 0 <= x < (1 << self.names) and all(
            any(((x >> (abs(a)-1)) & 1) ^ (a < 0) for a in c)
            for c in self.source)

    def history(self, u, v, A, mask, z):
        if len(A) != self.q-1:
            raise ValueError
        return (bits(u, self.width_bits)+bits(v, self.width_bits)
                +sum((bits(row, self.names+1) for row in A), ())
                +bits(mask, self.D)+(z,))


def recover(body, reply, threshold, rng: Random):
    """One classical attempt. reply(prefix) is a fresh, capped signed answer.

    No bucket test or conditioning. Guess the signs of a short random linear
    map and decode any resulting power tags. Use independent fair bits and
    an exact rational threshold for the proof, seeded bits for the pilot.
    """
    q, D = body.q, body.D
    u, v = rng.randrange(q), rng.randrange(q)
    z = rng.getrandbits(1)
    A = [rng.getrandbits(body.names+1) for _ in range(q-1)]
    if not 0 < threshold <= 1:
        raise ValueError
    length = ceil(4*(D+1)/threshold**2).bit_length()
    masks = [0]
    for _ in range(length):
        b = rng.getrandbits(D)
        masks += [a ^ b for a in masks]
    reads = []
    for i in range(D+1):
        shift = (1 << i) if i < D else 0
        reads.append([0]+[reply(body.history(u, v, A, m ^ shift, z)) for m in masks[1:]])
    for guess in range(1 << length):
        totals = [sum((-1)**parity(guess & a)*y for a, y in enumerate(row)) for row in reads]
        value = sum(int(totals[i]*totals[-1] < 0) << i for i in range(D))
        for candidate in body.field.unpack(value, body.t) or ():
            if body.verified(candidate):
                return candidate
    return None
