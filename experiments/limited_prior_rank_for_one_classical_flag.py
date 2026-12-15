"""Two half labels steered by one bit from a bounded-rank prior."""
from math import isqrt, sqrt

import numpy as np


def alphabet(k, rank):
    s = 1 << k
    if k < 2 or rank < 5:
        raise ValueError
    return 1 << (min((rank-1)//2, isqrt(s)).bit_length()-1)


def flag(k, N):
    """Subnormalized success vectors and the unconditional marginal.

    The failed state for word x is the marginal minus the successful
    density. The two signed means are therefore opposites.
    """
    s = 1 << k
    assert N > 1 and N*N <= s and N & (N-1) == 0
    schmidt = np.r_[sqrt(.5), np.full(2*N, 1/sqrt(4*N))]
    project = np.zeros((s, 2*N+1))
    x = np.arange(s)
    project[:, 0] = sqrt(.5)
    project[x, 1+x % N] = .5
    project[x, 1+N+(x//N) % N] = .5
    return project*schmidt, np.diag(schmidt**2)


def scores(k, N):
    """Passive correlation, proved additive gain and conditional weight."""
    r = (1 << k)-1
    d1 = (2*sqrt(4*N*N+2)+N-2)/(16*N*N)
    d2 = 1/(8*N*N)
    calls = (N-1)**2
    return (2*(2*(N-1)*d1+calls*d2)/r,
            calls*(sqrt(2)*N-1)/(8*N*N*r),
            calls/(2*N*N*r))


def rotate(k, index):
    """Scalar multiplication permutation on F_2^5 in the physical pilot."""
    if k != 5 or not 1 <= index < (1 << k):
        raise ValueError
    # X^5+X^2+1. Verify each permutation rather than relying on a table.
    powers = [index]
    for _ in range(k-1):
        last = 2*powers[-1]
        powers.append(last ^ 37 if last >= 32 else last)
    words = np.zeros(32, dtype=int)
    for b in range(k):
        words ^= ((np.arange(32) >> b) & 1)*powers[b]
    assert len(set(words)) == 32
    # Return j'=A^{-T} j and original addresses A^T i for transformed i.
    pullback = np.array([sum(((p & i).bit_count() & 1) << b
                             for b, p in enumerate(powers)) for i in range(32)])
    return words, pullback.argsort(), pullback
