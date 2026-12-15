"""Turn an approximate two-sign response into a balanced Gram isometry."""
from math import sqrt

import numpy as np

from prefix_energy_of_a_recombined_late_query import norms


def tag(v, y):
    return np.column_stack((v*(y == -1)[:, None], v*(y == 1)[:, None]))


def gram(v):
    return v@v.T


def balance(psi, terminal, q, phases, y, alpha):
    """Entries are real. Last dimension of terminal orders the two answers -, +."""
    if set(y) != {-1, 1} or not 0 < alpha <= 1:
        raise ValueError("both nonzero signs and a positive scale required")
    r = phases*q
    assert np.allclose(gram(psi)-gram(terminal), gram(q)-gram(r))
    l_neg, l_pos = [norms(q)[y == v].mean() for v in (-1, 1)]
    # Only used on nonzero costs. In the theorem use any large finite
    # reciprocal scaling when one side vanishes.
    c = (l_neg/l_pos)**.25
    scales = np.where(y > 0, c, 1/c)[:, None]
    b = scales*np.column_stack((q, tag(r, y)))
    ob = scales*np.column_stack((r, tag(q, y)))
    t = terminal*np.where(y[:, None] == [-1, 1], sqrt(alpha), 1/sqrt(alpha))
    assert np.allclose(gram(t)[y[:, None] != y[None, :]],
                       gram(terminal)[y[:, None] != y[None, :]])
    assert np.allclose([norms(b)[y == v].mean() for v in (-1, 1)],
                       2*sqrt(l_neg*l_pos))
    left = np.column_stack((psi, tag(t, y), ob))
    right = np.column_stack((tag(psi, y), t, b))
    residual = gram(left)-gram(right)
    assert np.max(abs(residual)) < 1.e-10
    bare = gram(left[:, :6+q.shape[1]])-gram(right[:, :6+q.shape[1]])
    missing = gram(psi)+gram(ob)-gram(tag(psi, y))-gram(b)
    # The inverse histories cancel same-sign terms. The terminal
    # perturbations fix the cross terms on an imperfect output.
    assert np.max(abs(bare[y[:, None] != y[None, :]])) < 1.e-10
    assert np.max(abs(missing[y[:, None] == y[None, :]])) < 1.e-10
    losses = np.max(abs(bare)), np.max(abs(missing))
    u, _, v = np.linalg.svd(left.T@right)
    U = u@v
    assert np.max(abs(U@U.T-np.eye(len(U)))) < 1.e-10
    assert np.max(abs(left@U-right)) < 1.e-8
    return U, t, b, losses


def blank(psi, phases, y, U, t, b, ports):
    """Only psi, U and the oracle are used in the actual conversion."""
    flat = np.zeros_like(b)
    sign = np.zeros((len(b), 4))
    incoming = np.zeros((len(b), 6))
    incoming[:, :2] = psi/sqrt(ports)
    oracle = np.tile(phases, (1, 3))
    for _ in range(ports):
        v = np.column_stack((incoming, oracle*flat))@U
        sign += v[:, :4]/sqrt(ports)
        flat = v[:, 6:]
    diff = norms(sign-tag(psi, y))
    budget = norms(t)+norms(b)/ports
    assert np.all(diff <= budget+1.e-8)
    prob = np.where(y < 0, norms(sign[:, :2]), norms(sign[:, 2:]))
    assert np.all(prob >= 1-2*np.sqrt(budget)-1.e-8)
    return prob, budget
