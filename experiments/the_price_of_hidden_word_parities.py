"""Information for one late parity when the other payloads can be queried."""
from math import ceil, log, log1p, sqrt

import numpy as np


def code(k):
    """Rows are hidden words, columns are their nonzero linear readings."""
    return np.array([[1-2*((x & j).bit_count() % 2) for j in range(1, 1 << k)]
                     for x in range(1 << k)])


def divergence(p, q):
    if not 0 < q < 1 or not 0 <= p <= 1:
        raise ValueError((p, q))
    a = p*log(p/q) if p else 0
    b = (1-p)*(log1p(-p)-log1p(-q)) if p < 1 else 0
    return (a+b)/log(2)


def cap(k, beta, ratio):
    """A lower bound in bits. ratio = maximum invocations / adversary scale."""
    if k < 1 or not 0 <= beta <= 1 or ratio < 0:
        raise ValueError
    eta = 4*ratio
    if eta >= beta:
        return 0.
    v = ((1/sqrt(2**k-1)+eta)/(1+eta))**2
    p = (v+(beta-eta)/(1+eta))/(1+v)
    return divergence(p, v/(1+v))


def geometric(k, beta, ratio):
    """A lower bound for ratio = geometric weight / scale, no call cap."""
    if not 0 < beta <= 1 or ratio < 0:
        raise ValueError
    t = ceil(12/beta**2)
    return cap(k, 7/8, 512*t*ratio)/t


def transforms(k):
    """Invertible affine changes, with the signed physical parity requested."""
    from itertools import permutations
    signs = code(k)
    for perm in permutations(range(1, 2**k)):
        linear = (0, *perm)
        if not all(linear[i ^ j] == linear[i] ^ linear[j]
                   for i in linear for j in linear):
            continue
        for b in linear:
            images = [u ^ b for u in linear]
            table = signs[images]
            signed = table[0]*table
            dual = [int(np.flatnonzero((signed == col[:, None]).all(axis=0))[0])
                    for col in signs.T]
            correction = table[0][dual]
            assert np.array_equal(table[:, dual]*correction, signs)
            yield images, dual, correction
