"""Read a protected bit on the full affine-line print from a public syndrome.

Field coefficients and a soft plurality are used at the line stage.
The only hard decision made on a repetition chain is inside a sweep of
all gap thresholds. A result is returned only after literal verification.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import chain, product

from decode_a_received_marked_regular_syndrome import representative, syndrome
from majority_on_uniform_reached_regular_syndromes import Evaluation, Product, cost, thresholds
from near_uniform_protected_syndromes_by_affine_sampling import Field


class BinaryPolynomial:
    """Last W coordinate, an evaluation without the last binary form."""

    def __init__(self, base):
        self.base = base
        self.width = base.q
        self.distance = base.q-base.length+1

    @lru_cache(maxsize=4096)
    def decode(self, row):
        a = self.base.field_coefficients(row)
        if a is None or any(v > 1 for v in a):
            return None
        out = self.base.evaluate(a)
        return out if cost(row, out) < self.distance else None


class Parallel:
    """One copy of a binary code per coefficient bit of a field symbol."""

    def __init__(self, binary):
        self.binary = binary
        self.width = binary.width
        self.distance = binary.distance

    @lru_cache(maxsize=4096)
    def decode(self, row):
        result = [0]*self.width
        for j in range(self.binary.q.bit_length()-1):
            trial = self.binary.decode(tuple(None if a is None else (a >> j)&1 for a in row))
            if trial is None:
                return None
            for i,b in enumerate(trial):
                result[i] |= b << j
        return tuple(result) if cost(row, result) < self.distance else None


def field_tensor(q, modulus, length, order):
    if order < 1:
        raise ValueError("positive tensor order required")
    base = Evaluation(q,modulus,length)
    code = BinaryPolynomial(base)
    for _ in range(order-1):
        code = Product(code,Parallel(base))
    return code


def proved_rate(delta, m, q):
    """Guaranteed errors-and-erasures fraction; no rounding in the reader."""
    if not 0 < delta <= 1 or not 1 <= m <= q:
        raise ValueError("invalid distance or slot count")
    # Smallest dyadic tau on this grid satisfying the collision bound.
    s = 1 << (32+q.bit_length()+delta.denominator.bit_length())
    lo,hi = -1,s
    while lo+1 < hi:
        i = (lo+hi)//2
        if i*i >= 2*(m-1)*delta*s*(s-i):
            hi = i
        else:
            lo = i
    tau = F(hi,s)
    price = (1-tau)*m*delta*F(q-m+1,2*q)
    return tau,price


def soft_thresholds(guesses):
    # Each pair is a value and a nonnegative integer numerator of the
    # confidence. All denominators in a call agree.
    for n in sorted({0,*(gap for _,gap in guesses)}):
        yield tuple(value if gap > n else None for value,gap in guesses)


def plurality(counter):
    first = counter.most_common(2)
    if not first:
        return 0,0
    value,score = first[0]
    return value,score-(first[1][1] if len(first) > 1 else 0)


class AffineDecoder:
    """The public addresses include zero directions and repeated points."""

    def __init__(self, field, dimension, slots, outer):
        self.field, self.outer = field,outer
        self.points = tuple(product(range(field.q),repeat=dimension))
        self.index = {x:i for i,x in enumerate(self.points)}
        if outer.width != len(self.points):
            raise ValueError("field table size")
        self.m = slots
        self.inner = Evaluation(field.q,field.modulus,slots)
        self.width = len(self.points)**2*self.inner.width
        self.tau,self.rate = proved_rate(F(outer.distance,outer.width),slots,field.q)

    @classmethod
    def printed(cls, q, length, order, slots):
        f = Field(q)
        return cls(f,2*order-1,slots,field_tensor(q,f.modulus,length,order))

    def lines(self):
        for u,v in product(self.points,repeat=2):
            yield tuple(self.index[x] for x in self.field.sample(u,v,self.m))

    def encode_row(self, values):
        return tuple(chain.from_iterable(self.inner.forms.words[b]
                     for b in self.inner.evaluate(values)))

    def encode(self, table):
        return tuple(chain.from_iterable(
            self.encode_row([table[x] for x in points]) for points in self.lines()))

    @lru_cache(maxsize=8192)
    def line(self, row):
        for guess in thresholds(row,self.inner.forms):
            poly = self.inner.field_coefficients([self.inner.index.get(v) for v in guess])
            if poly is not None:
                gap = self.inner.distance-cost(row,self.encode_row(poly))
                if gap > 0:
                    return poly,gap
        return None,0

    def incident(self, received, hard=False):
        if len(received) != self.width:
            raise ValueError("affine print length")
        scores = [Counter() for _ in self.points]
        w = self.inner.width
        for i,positions in enumerate(self.lines()):
            poly,gap = self.line(tuple(received[i*w:i*w+w]))
            if poly is not None:
                for j,x in enumerate(positions):
                    scores[x][poly[j]] += 1 if hard else gap
        return [plurality(c) for c in scores]

    def candidates(self, received, hard=False):
        # Return even beyond-radius proposals for literal checking.
        guesses = self.incident(received,hard)
        if hard:
            guesses = [(v,int(g > 0)) for v,g in guesses]
        seen = set()
        for erased in soft_thresholds(guesses):
            table = self.outer.decode(erased)
            if table is not None and table not in seen:
                seen.add(table)
                yield table

    def decode(self, received):
        for table in self.candidates(received):
            if cost(received,self.encode(table)) < self.width*self.rate:
                return table
        return None


def chain_guesses(layout, rep):
    # Omitted forms vanish in every dense direction.
    k = layout.k
    guesses = [(0,k+1)]*layout.c.size
    for i,triple in enumerate(layout.triples):
        base = layout.fixed+3*k*i
        for j,pos in enumerate(triple):
            amount = sum(rep[base+j:base+3*k:3])
            guesses[pos] = int(2*amount>k),abs(2*amount-k)
    yield from soft_thresholds(guesses)


def read_bit(layout, rhs, decoder, *, hard=False, single=False, on_verified=None):
    """No true lift or injection table is supplied. Declines pay the default zero."""
    if layout.c.size != decoder.width:
        raise ValueError("wrong dense block width")
    rep = representative(layout,rhs)
    if rep is None:
        return 0,"inconsistent",0
    tries = 0
    for row in chain_guesses(layout,rep):
        if single and tries:
            break
        tries += 1
        for table in decoder.candidates(row,hard):
            encoded = decoder.encode(table)
            bits = int.from_bytes(bytes(sum(b << i for i,b in enumerate(encoded[j:j+8]))
                                        for j in range(0,len(encoded),8)), "little")
            # Affine encodings always vanish on zero forms and respect
            # every public triple. The other dense equations are verified.
            lift = layout.lift(bits)
            if any(syndrome(layout,lift)):
                continue
            candidate = bytearray(a ^ b for a,b in zip(rep,lift))
            if sum(candidate) <= layout.t and syndrome(layout,candidate) == rhs:
                mark = candidate[layout.marker]
                if on_verified is not None:
                    on_verified(candidate)
                return mark,"verified",tries
    return 0,"decline",tries
