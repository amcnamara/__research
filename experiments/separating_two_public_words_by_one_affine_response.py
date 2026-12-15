"""A conditional SAT reader using only affine cuts of two-word sources.

The caller supplies a bounded proposal algorithm. Its shared coins freeze a
total function on *all* source strings. In the stated theorem the function
is affine. The construction never supplies a word of the input formula.
"""
from dataclasses import dataclass
from itertools import combinations

from recovering_a_witness_from_an_unsigned_public_duration import (
    gl, ok, parity, parity_gate, product_gate, scoped, support)


@dataclass(frozen=True)
class Pair:
    n: int
    k: int
    size: int
    rows: tuple
    operations: tuple
    left: tuple
    right: tuple
    tag_map: tuple

    def dummy(self, t):
        """Only tag positions. Common names may all be set to zero."""
        return sum(parity(t & mask) << (i-1) for i, mask in self.tag_map)

    def extend(self, x, t):
        """For checking the construction. This is not called by the decoder."""
        w = x | (t << self.n)
        for out, mask, kind, value in self.operations:
            if kind == "and":
                bit = int(w & mask == mask)
            else:
                bit = value ^ parity(w & mask)
            w |= bit << (out-1)
        return w


def make_pair(n, clauses, a, b):
    """Two independent lists of affine functions. Constants occupy bit zero.

    Reserve n+1,...,n+k for the tag. All computation is pure in one of
    the two input blocks. The only mixed requirements are ternary clauses.
    """
    k = len(a)
    assert n >= 3 and k == len(b) and k
    last = n+k
    gates = []
    rows = set(clauses)

    def fresh(kind, args, value=0):
        nonlocal last
        last += 1
        assert len(set(args)) == len(args) <= 2
        if kind == "and":
            rows.update(product_gate(last,*args,last))
        else:
            rows.update(parity_gate([*args,last],value,last))
        gates.append((last,sum(1 << (i-1) for i in args),kind,value))
        return last

    def dot(h):
        assert 0 <= h < (2 << n)
        args = [1+i for i in support(h >> 1)]
        while len(args) > 2:
            args[:2] = [fresh("xor",args[:2])]
        return fresh("xor",args,h & 1)

    left = [dot(h) for h in a]
    right = [dot(h) for h in b]
    same = None
    for s,t in zip(left,right,strict=True):
        eq = fresh("xor",[s,t],1)
        same = eq if same is None else fresh("and",[same,eq])
    right[0] = fresh("xor",[right[0],same])

    def allow(tag, s, t):
        rows.add(tuple(sorted((tag,-s,-t),key=abs)))
        rows.add(tuple(sorted((-tag,s,t),key=abs)))

    tags = list(range(n+1,n+k+1))
    tag_map = [(v,1 << i) for i,v in enumerate(tags)]
    for i in range(k):
        allow(tags[i],left[i],right[i])
    for i,j in combinations(range(k),2):
        tag = fresh("xor",[tags[i],tags[j]])
        tag_map.append((tag,(1 << i)+(1 << j)))
        allow(tag,fresh("xor",[left[i],left[j]]),
              fresh("xor",[right[i],right[j]]))
    return Pair(n,k,last,tuple(sorted(rows)),tuple(gates),
                tuple(left),tuple(right),tuple(tag_map))


def direction(pair, cut):
    """Recover the induced parity by k+1 evaluations with identical coins."""
    base = cut(0)
    return sum((cut(pair.dummy(1 << i)) ^ base) << i for i in range(pair.k))


def conditional(n,k,c,r,rng):
    """Uniform (A,B) given (A+B)^T c = r over F2, for c nonzero."""
    pivot = (c & -c).bit_length()-1
    assert 0 <= pivot < k and 0 < c < (1 << k)
    a = [rng.getrandbits(n+1) for _ in range(k)]
    b = [rng.getrandbits(n+1) if i != pivot else 0 for i in range(k)]
    b[pivot] = r
    for i in support(c):
        b[pivot] ^= a[i]
        if i != pivot:
            b[pivot] ^= b[i]
    return a,b


@dataclass(frozen=True)
class Row:
    d: int

    @staticmethod
    def history(r):
        return r


def one_mode(n, clauses, k, c, propose, gain, rng):
    """One Walsh list. propose includes preprocessing and bounded simulation."""
    def pulse(r):
        a,b = conditional(n,k,c,r,rng)
        p = make_pair(n,clauses,a,b)
        cut = propose(p.size,p.rows,rng)
        return int(direction(p,cut) == c)
    modes = gl(Row(n+1),pulse,gain,rng)
    return next((h >> 1 for h in sorted(modes)
                 if h & 1 and ok(clauses,h >> 1)),None)


def attempt(n, clauses, params, propose, rng):
    """One isolation and decoding attempt for an arbitrary proper body.

    params(N) returns tag width and the positive listing threshold certified
    for N-bit unique payloads. An invalid proposal on a nonpair can give
    arbitrary pulses. No result is accepted until verification.
    """
    width = rng.getrandbits((n+1).bit_length())
    if width > n+1:
        return None
    h = [rng.getrandbits(n+1) for _ in range(width)]
    count, body = scoped(n,clauses,h)
    k, gain = params(count)
    c = rng.getrandbits(k)
    if not c:
        return None
    y = one_mode(count,body,k,c,propose,gain,rng)
    if y is None:
        return None
    x = y & ((1 << n)-1)
    return x if ok(clauses,x) else None
