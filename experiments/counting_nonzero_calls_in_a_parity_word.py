"""Bounds and a four-call encoder for comparison on one fixed parity memory."""
from math import sqrt

import numpy as np

from the_price_of_hidden_word_parities import code


def paid_qubit(k, t):
    """Upper bound when the paid masks have rank t over GF(2)."""
    if t < 1 or t > k:
        raise ValueError
    s, n = 1 << k, 1 << (k-t)
    a, b = 1-n/s, sqrt(n-1)
    c = 0 if not b else 2*b/(a+sqrt(a*a+8*b*b))
    return 2*sqrt(1-c*c)*(a+b*c)/(s-1)


def split(k, dim):
    """Power-of-two half alphabet and classical prefix alphabet."""
    s = 1 << k
    if not 5 <= dim <= s:
        raise ValueError
    raw = max(2, min((dim-1)//2, s//dim))
    N = 1 << (raw.bit_length()-1)
    T = 1 << ((dim//(2*N+1)).bit_length()-1)
    assert T*N*N <= s and T*(2*N+1) <= dim
    assert N*5 >= min(dim, s/dim)
    return N, T


def lower(k, dim):
    if not 2 <= dim <= 1 << k or k < 2:
        raise ValueError
    r = (1 << k)-1
    if dim <= 4:
        return 3*(44/75-1/sqrt(3))/r
    N, T = split(k, dim)
    return T*(N-1)**2/r*(sqrt(3/N)-1/N)/4


def encode(k, N, T):
    """Conditional state rows. Two coherent labels, one known prefix."""
    n = N.bit_length()-1
    if (1 << n) != N or T & (T-1) or T*N*N > 1 << k:
        raise ValueError
    x = np.arange(1 << k)
    base = (2*N+1)*((x//(N*N)) % T)
    psi = np.zeros((len(x), T*(2*N+1)))
    psi[x, base] = sqrt(.75)
    psi[x, base+1+x%N] = sqrt(.125)
    psi[x, base+1+N+((x//N) % N)] = sqrt(.125)
    return psi


def read(psi, N, T, j, h, phases):
    """Four absolute offsets at a different question, then a signed readout.

    The unreported orthogonal complement returns an independent fair coin.
    """
    assert 0 < j < T*N*N and h in (-1, 1)
    c, d, e = j % N, j//N % N, j//(N*N)
    assert c and d
    C = code(N.bit_length()-1)
    u, v = C[:, c-1], C[:, d-1]
    weights = np.zeros(len(psi))
    answer = np.zeros(len(psi))
    for w in range(T):
        hw = h*(-1)**((w & e).bit_count())
        label = np.r_[u, hw*v]/sqrt(2*N)
        start = (2*N+1)*w
        # Pull the requested direction to one wire and condition the
        # sibling read on that wire. All other components stay untouched.
        z = psi[:, start+1:start+1+2*N]@label
        for a in phases.T:
            weights += z*z
            z *= a
        answer += 2*h*z*psi[:, start]
    return answer, weights


def support(V, h):
    """Test whether a word has nonzero projection off the cheap span.

    Rows of V are pure states. No explicit oracle must be supplied.
    """
    k = len(V).bit_length()-1
    C = code(k)
    p = []
    for j in C.T:
        _, a, right = np.linalg.svd(V[j == -h], full_matrices=True)
        z = V@right[(a > 1.e-9).sum():].conj().T
        p.append(np.linalg.norm(z, axis=1)**2)
    return np.array(p).T
