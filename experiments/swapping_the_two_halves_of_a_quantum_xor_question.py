"""Receiver information on a coherent exchange, with two untouched references."""

from math import log2, prod, sqrt
import numpy as np


def entropy(psi, indices):
    """Entropy in bits from the Schmidt coefficients of a pure vector."""
    rest = tuple(i for i in range(psi.ndim) if i not in indices)
    rows = prod(psi.shape[i] for i in indices)
    matrix = psi.transpose(indices + rest).reshape(rows, -1)
    probs = np.linalg.svd(matrix, compute_uv=False) ** 2
    nonzero = probs[probs > 0]
    return float(-nonzero @ np.log2(nonzero))


def receiver(psi, message, side):
    ref = (6, 7)
    joint = side + (message,)
    return (entropy(psi, joint) + entropy(psi, side + ref)
            - entropy(psi, side) - entropy(psi, joint + ref)) / 2


def route(psi, flag, first, second):
    """Swap a pair of axes on the active flag only."""
    active = [slice(None)] * psi.ndim
    active[flag] = 1
    out = psi.copy()
    out[tuple(active)] = psi.swapaxes(first, second)[tuple(active)]
    return out


def trial(d, r):
    # Flags, question places, outgoing registers, purifying places.
    psi = np.zeros((2, 2) + (d,) * 6)
    for bit, prob in enumerate((1 - r, r)):
        for a in range(d):
            for b in range(d):
                psi[bit, bit, a, b, 0, 0, a, b] = sqrt(prob) / d
    psi = route(route(psi, 0, 2, 4), 1, 3, 5)
    # Sending changes ownership, never the axes of the vector.
    left_to_right = receiver(psi, 4, (1, 3, 5))
    right_to_left = receiver(psi, 5, (0, 2))
    psi = route(route(psi, 0, 2, 5), 1, 3, 4)
    assert abs(np.linalg.norm(psi[:, :, :, :, 0, 0]) - 1) < 1e-12

    # Resolve the reference into the two swap eigenspaces. Transposing
    # their real projectors prepares the corresponding question ensembles.
    errors = [abs(cost - r * log2(d)) for cost in (left_to_right, right_to_left)]
    bias = 0.0
    for sign in (1, -1):
        state = (psi + sign * psi.swapaxes(6, 7)) / 2
        mass = np.vdot(state, state).real
        score = np.vdot(state, state[::-1, ::-1]).real
        bias += sign * score
        errors.extend((abs(mass - (d + sign) / (2 * d)),
                       abs(score / mass - sign * 2 * sqrt(r * (1 - r)))))
    errors.append(abs(bias - 2 * sqrt(r * (1 - r))))
    assert max(errors) < 1e-11, (d, r, errors)
    return max(errors)


if __name__ == "__main__":
    results = [trial(d, r) for d in (2, 3, 4, 5)
               for r in (0, 2 ** -15, 1 / 64, 1 / 10, 1 / 4, 1 / 2)]
    print(len(results), "coherent swaps, two charges and two sign tests each, error < 1e-11")
