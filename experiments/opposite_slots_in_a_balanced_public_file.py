"""An ordered matching for a uniform late question on the middle slice."""
from itertools import permutations, product
from math import sqrt

import numpy as np


def ordered(slots):
    """Generate (matching in order, compatible file, first-endpoint questions)."""
    if slots < 2 or slots % 2:
        raise ValueError("need a positive even number of slots")
    for order in permutations(range(slots)):
        for bits in product((0, 1), repeat=slots//2):
            mask = sum(1 << order[2*j+b] for j, b in enumerate(bits))
            yield order, mask, order[::2]


def paired_witness(B, side):
    """One slot-oracle filter on each half of the paired cross block.

    side[0] and side[1] are matrices of physical bits on plus and minus.
    Use the factorization rather than SVD of every Kronecker product.
    """
    plus, minus = side
    n, m = B.shape
    assert n == len(plus) and m == len(minus)
    assert plus.shape[1] == minus.shape[1]
    cross = np.kron(B, B.conj().T)
    v = np.full(m*n, 1/sqrt(m*n))
    assert np.allclose(cross@v, v)
    assert np.allclose(cross.conj().T@v, v)
    assert np.isclose(np.linalg.norm(B, 2), 1)

    def left(x):
        return np.repeat(x, m if len(x) == n else n, axis=0)

    def right(x):
        return np.tile(x, (m if len(x) == n else n, 1))

    maximum = 0
    for which, (x, y) in enumerate(((left(plus), left(minus)), (right(minus), right(plus)))):
        # Equal dimensions in the pilot. Different lengths exchange order
        # on the minus side, so compute each filter with its own indexing.
        for p, q, a, b in zip(plus.T, minus.T, x.T, y.T, strict=True):
            factor = B*(p[:, None] != q[None, :])
            if which:
                target = np.kron(B, factor.conj().T)
            else:
                target = np.kron(factor, B.conj().T)
            assert np.allclose(cross*(a[:, None] != b[None, :]), target)
            maximum = max(maximum, np.linalg.norm(factor, 2))
    return maximum


def conditional(a, positions):
    """Average pure one-qubit preparations and signed local weights given order.

    a maps each mask to (two-component state, signed scores, active weights).
    The last two components are vectors indexed by physical slot.
    """
    vector = np.stack([x[0] for x in a.values()])
    eig = np.linalg.eigvalsh(vector.T@vector/len(vector))
    entropy = -sum(x*np.log2(x) for x in eig if x > 0)
    score = np.mean([x[1][list(positions)] for x in a.values()])
    bins = [[], []]
    for mask, (_, _, weights) in a.items():
        for j in positions:
            bins[(mask >> j) & 1].append(weights[j])
    return entropy, score, *map(np.mean, bins)
