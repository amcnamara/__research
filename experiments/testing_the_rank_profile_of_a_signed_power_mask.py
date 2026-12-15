"""Binary PC and exterior multiplication checks on the original odd-power tags.

The six-name controls replace the growing switches only at cap three. The
power-mask checks use actual tower coordinates, including the small subfield.
No part of this script searches an unbounded proof space.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, parity
from reading_a_surviving_bit_by_splitting_public_multiplication_maps import (
    Closure, solve, support)
from check_a_signed_answer_without_the_selecting_polynomial import keep, words


def rank(vs):
    pivots = {}
    for x in vs:
        while x:
            j = x.bit_length()-1
            if j in pivots:
                x ^= pivots[j]
            else:
                pivots[j] = x
                break
    return len(pivots)


def monomials(n, d):
    return [sum(1 << j for j in c) for c in combinations(range(n), d)]


def symbol_dim(n, mask, s, d):
    """Rank of wedge multiplication from degree d by the degree-s part."""
    top = [x for x in mask if x.bit_count() == s]
    loc = {v: i for i, v in enumerate(monomials(n, d+s))}
    return rank(sum(1 << loc[m | v] for v in top if not (m & v))
                for m in monomials(n, d))


def tag(n, x, t):
    f = Alphabet(n)
    p = x
    sq = f.mul(x, x)
    out = 1
    for j in range(t):
        out ^= p << (1+j*f.degree)
        p = f.mul(p, sq)
    return out


def top_table(n, r, t, s):
    """Möbius inversion at squarefree monomials through degree s in r letters."""
    a = {x: tag(n, x, t) for k in range(s+1) for x in monomials(r, k)}
    for i in range(r):
        for x in a:
            if (x >> i) & 1:
                a[x] ^= a[x ^ (1 << i)]
    return a


def drop(mask, n, repl):
    """Kill a linear relation by substituting for the final letter."""
    assert 0 <= repl < 1 << (n-1)
    out = set()
    for term in mask:
        if term < 1 << (n-1):
            out.symmetric_difference_update([term])
        else:
            y = term ^ (1 << (n-1))
            for i in support(repl & ~y):
                out.symmetric_difference_update([y | (1 << i)])
    return out


def actual_masks():
    rng = Random(30651855)
    for n, r, limit in [(16, 16, 0), (24, 16, 0), (24, 16, 16), (16, 16, 5), (16, 16, 2)]:
        t = limit or n.bit_length()**2-1
        s = (2*t).bit_length()-1
        B = r//(s+2)
        table = top_table(n, r, t, s)
        d = Alphabet(n).degree
        total = Counter()
        special = 1+d*((1 << (s-1))-1)
        for _ in range(5):
            x = rng.getrandbits(r)
            a = 0
            for y, v in table.items():
                if not (y & ~x):
                    a ^= v
            assert a == Alphabet(n).tag(x, t)
        for i in range(8):
            h = rng.getrandbits(1+t*d)
            assert (h >> special) & ((1 << r)-1)
            top = {v for v, tagv in table.items()
                   if v.bit_count() == s and parity(h & tagv)}
            for lost in range(B):
                linear = r-lost
                ranks = []
                for j in range(B-lost):
                    out = symbol_dim(linear, top, s, j)
                    ranks.append(out)
                    back = ranks[j-s] if j >= s else 0
                    assert out+back == comb(linear, j)
                    total[lost] += 1
                if lost == 0 and i == 0:
                    print("tower", n, r, t, s, len(top), "first ranks", ranks)
                top = drop(top, linear, rng.getrandbits(linear-1))
        # If we omit the consecutive exponent, the projection can disappear.
        h = ((1 << (1+t*d))-1) ^ (((1 << d)-1) << special)
        if d > r:
            h |= ((1 << (d-r))-1) << (special+r)
        if t == (1 << (s-1)):
            assert not any(parity(v & h) for y, v in table.items() if y.bit_count() == s)
        print("exact layers", total)

    # Three disjoint volumes. Killing a single direction from one block
    # destroys one volume. This time the one-degree loss is attained.
    s = 3
    form = {7, 56, 448}
    for lost in range(4):
        n = 9-lost
        homology = []
        for j in range(n+1):
            outgoing = symbol_dim(n, form, s, j)
            incoming = symbol_dim(n, form, s, j-s) if j >= s else 0
            homology.append(comb(n, j)-outgoing-incoming)
        assert next(i for i, h in enumerate(homology) if h) == 3-lost
        print("sharp depth", lost, homology)
        # At the next step permute the last letter of a new volume to the end.
        if lost < 3:
            pos = 8-3*lost
            form = {m for m in form if not (m >> pos & 1)}
            assert all(v < 1 << (n-1) for v in form)


def six():
    # Every forbidden cube on these six names has a different support.
    # The zero word is the only point left. Thus cap 3 sees no linear relation.
    pairs = [(56,16), (25,1), (11,9), (26,26), (41,32), (19,2),
             (7,4), (35,35), (13,8), (49,1), (42,32)]
    assert len({m for m, _ in pairs}) == len(pairs)
    rows = [tuple((1+i)*(-1 if (x >> i) & 1 else 1) for i in support(m))
            for m, x in pairs]
    assert words(6, rows) == [0]
    return rows


def cell_layout(blocks, signed):
    out = []
    for j in range(blocks):
        for row in six():
            cs = []
            for v in row:
                k = j+blocks*(abs(v)-1)
                cs.append((k+1)*(-1 if (v < 0) ^ ((signed >> k) & 1) else 1))
            out.append(tuple(cs))
    return sorted(out)


def pc():
    n = 18
    rng = Random(3166)
    U = 7 | (rng.getrandbits(n-3) << 3)
    f = Alphabet(n)
    t = n.bit_length()**2-1
    # Sparse legal masks selecting all powers through 3 or through 7.
    # Compute their actual ANF independently of the multiplication gates.
    masks = [rng.getrandbits(1+f.degree*l) for l in (2,4)]
    table = top_table(n, n, 4, 3)
    by_case = Counter()
    for x, const in product([0, 189077], range(2)):
        cs = cell_layout(3, x)
        eq = (U << 1) | const
        c = Closure(n, 3)
        for row in cs:
            c.add(c.failure(row))
        assert c.dims() == (1, 19, 172, 955)
        c.add(eq)
        assert c.dims() == (1, 18, 154, 801)
        for k in range(3):
            assert not c.directions(k)[0]
        alive = bool(keep([x], [eq]))
        for deg, h in enumerate(masks, 2):
            p = sum(1 << c.location[m] for m, v in table.items() if parity(h & v))
            y = parity(h & f.tag(x, t))
            assert c.monos[p.bit_length()-1].bit_count() == deg
            assert parity(sum(1 << i for i,m in enumerate(c.monos) if m & x == m) & p) == y
            for b in range(2):
                d = Closure(n, 3)
                for row in cs:
                    d.add(d.failure(row))
                d.add(eq)
                d.add(p ^ b)
                want = (1,18,153,783) if deg == 2 else (1,18,154,800)
                assert d.dims() == want
                by_case[deg, "dead" if not alive else "true" if b == y else "false"] += 1
    # Pinning the first cell to a falsifying triple destroys the conclusion
    # that the constant survives. A too-large cap also resolves a small cell.
    base = six()
    assert not solve(6, base, [2 << j | ((16 >> j) & 1) for j in (3,4,5)]).profiles[0]
    assert solve(6, base, [], degree=6, selector=0).verified == (0,)
    print("three cells", by_case)


if __name__ == "__main__":
    pc()
    actual_masks()
