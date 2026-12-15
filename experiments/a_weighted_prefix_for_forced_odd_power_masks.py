"""Fixed-order prefix minimax for the odd-power code on original witnesses.

No hidden circuit witness is required in the designated opposite slots.
Filters are committed before the query mask.
"""
from fractions import Fraction as F

from one_activation_body_for_all_hashes_and_parity_masks import parity


def fee(m, t):
    """Exact to 2t, zero when we only know an exponentially small upper bound."""
    return F(1, 1 << (m-1)) if 0 < m <= 2*t else F(0)


def c(i, t):
    if i < 0:
        return F(1, 1 << -i)
    if i >= (2*t).bit_length():
        return F(0)
    return fee(1 << i, t)


def weights(d, t):
    """Unnormalized rational weights. Cost is polynomial in d and t."""
    assert d >= 1 and t >= 2
    L = (2*t).bit_length()
    terms = [(c(i,t)-c(i+1,t)/2) for i in range(L)]
    w = []
    for j in range(d):
        rem = sum((terms[i]*w[j-i] for i in range(1,min(L,j+1))), F(0))
        w.append((F(1,2)-rem)/terms[0])
    w.append(1-sum(c(i,t)*w[d-i] for i in range(1,min(L,d+1))))
    assert min(w) > 0
    return w


def regional_map(d, q, j, prefix, known):
    """Only undesignated sources are known. Prefix is in low-endian order."""
    base = prefix
    directions = []
    for i in range(d):
        shift = d+i*q
        if i < j:
            base |= known[i,prefix >> i & 1] << shift
        else:
            base |= known[i,0] << shift
            directions.append((1 << i) | ((known[i,0]^known[i,1]) << shift))
    return base,directions


def component(base, directions, rows, cap):
    """Yield up to cap DISTINCT words on this single intersection."""
    # Free parameters of the known regional graph.
    r = len(directions)
    # Substitution and triangular elimination, using the lowest set bit as pivot.
    pivots = {}
    for mask, value in rows:
        bits = sum(parity(mask & v) << i for i,v in enumerate(directions))
        b = value ^ parity(mask & base)
        while bits:
            low = bits & -bits
            if low not in pivots:
                pivots[low] = bits,b
                break
            m,p = pivots[low]
            b ^= p
            bits ^= m
        if not bits and b:
            return
    free = [1 << i for i in range(r) if 1 << i not in pivots]
    for index in range(min(cap,1 << len(free))):
        z = sum(bit for i,bit in enumerate(free) if index >> i & 1)
        for bit in sorted(pivots,reverse=True):
            mask, value = pivots[bit]
            if value ^ parity(mask & z):
                z ^= bit
        x = base
        for i,v in enumerate(directions):
            if z >> i & 1:
                x ^= v
        yield x


def regional_size(d, q, j, prefix, known, filters, cap):
    """Count distinct retained words, saturated at cap. No counting oracle."""
    base,directions = regional_map(d,q,j,prefix,known)
    seen = set()
    for rows in filters:
        for x in component(base,directions,rows,cap):
            seen.add(x)
            if len(seen) == cap:
                return cap
    return len(seen)


def regional_fee(d, q, j, prefix, known, filters, t):
    return fee(regional_size(d,q,j,prefix,known,filters,2*t+1),t)
