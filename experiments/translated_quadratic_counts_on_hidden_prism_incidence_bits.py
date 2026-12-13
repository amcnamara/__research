"""Use exact signed counts in units of one raw live completion.

An address is a linear mask and pairs of binary masks. A phase is the
XOR of the linear evaluation and the products of evaluations in each pair.
Support and sign are used only in the test oracles.
"""
from dataclasses import dataclass

from hidden_walsh_query_on_the_colored_matched_prism import CandidateSpace, parity


def combine(bits, columns):
    out = 0
    for i, c in enumerate(columns):
        if (bits >> i) & 1:
            out ^= c
    return out


def coords(v, columns):
    pivots = {}
    for i, c in enumerate(columns):
        bit = 1 << i
        while c:
            z = c.bit_length()-1
            if z not in pivots:
                pivots[z] = c, bit
                break
            c ^= pivots[z][0]
            bit ^= pivots[z][1]
        if not c:
            raise ValueError("dependent forms")
    ans = 0
    while v:
        z = v.bit_length()-1
        if z not in pivots:
            return None
        v ^= pivots[z][0]
        ans ^= pivots[z][1]
    return ans


def duals(r):
    """Rows of I, A and I+A. Use a 3-block at the front for odd size."""
    if r < 2:
        raise ValueError("at least two products")
    I = tuple(1 << j for j in range(r))
    A = [2, 4, 3] if r % 2 else []
    for j in range(len(A), r, 2):
        A.extend((2 << j, 3 << j))
    return I, tuple(A), tuple(x ^ y for x, y in zip(I, A, strict=True))


@dataclass(frozen=True)
class Address:
    shift: int
    products: tuple

    def spin(self, x):
        out = parity(self.shift, x)
        for u, v in self.products:
            out ^= parity(u, x) & parity(v, x)
        return 1-2*out

    def coefficient(self, m, a):
        """2^m times a Fourier entry, on our independent-pair queries."""
        forms = tuple(u for pair in self.products for u in pair)
        t = coords(self.shift ^ a, forms)
        if t is None:
            return 0
        bit = 0
        for i in range(len(self.products)):
            bit ^= ((t >> (2*i)) & 3) == 3
        return (1-2*bit) << (m-len(self.products))


def triple(shift, columns):
    r = len(columns)//2
    assert 2*r == len(columns)
    for A in duals(r):
        # Coordinates of e_i in the row basis are rows of A^{-T}.
        pairs = tuple((combine(coords(1 << i, A), columns[:r]), columns[r+i])
                      for i in range(r))
        yield Address(shift, pairs)


def synthetic_count(m, a, d, address):
    return (address.coefficient(m, 0) + (1-2*d)*address.coefficient(m, a))//2


def signal(m, address, response):
    """Return zero for a miss or the Walsh sign on a hit."""
    twice = 2*response - address.coefficient(m, 0)
    amplitude = 1 << (m-len(address.products))
    if 2*abs(twice) <= amplitude:
        return 0
    return 1 if twice > 0 else -1


def block_sign(m, center, directions, oracle):
    if not directions:
        q = Address(center, ())
        return signal(m, q, oracle(q))
    a, b, c = triple(center, directions)
    hit = signal(m, a, oracle(a))
    if not hit:
        return 0
    return hit * signal(m, b, oracle(b)) * signal(m, c, oracle(c))


def blocks(m, draws, cap):
    if cap < 0 or len(draws) > m:
        raise ValueError("bad product or sample budget")
    space = CandidateSpace(m, draws)
    if space.size != 1 << (m-len(draws)):
        return
    r = min(cap, len(space.free)//2)
    if r == 1:
        r = 0
    z = space.name(0)
    directions = tuple(space.name(1 << j) ^ z for j in range(2*r))
    for j in range(space.size >> (2*r)):
        yield space.name(j << (2*r)), directions


def decide(m, draws, cap, oracle):
    """Choose cap with signal strictly exceeding twice the tolerance."""
    for center, directions in blocks(m, draws, cap):
        if draws:
            q = next(triple(center, directions)) if directions else Address(center, ())
            if signal(m, q, oracle(q)):
                return 1
        else:
            s = block_sign(m, center, directions, oracle)
            if s:
                return int(s < 0)
    return 0
