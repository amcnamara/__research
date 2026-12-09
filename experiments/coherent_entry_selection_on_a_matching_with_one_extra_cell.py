"""Reference amplitudes for the nested original-entry search; small dense simulation."""

from dataclasses import dataclass
from functools import cache
from math import asin, ceil, pi, sin, sqrt

import numpy as np


@dataclass(frozen=True)
class Search:
    size: int
    steps: int
    prepare: np.ndarray
    reflect: np.ndarray

    def unitary(self, marks):
        signs = np.ones(2 * self.size)
        signs[self.size:] = 1 - 2 * np.array(marks, dtype=int)
        turn = self.reflect * signs
        return np.linalg.matrix_power(turn, self.steps) @ self.prepare


@cache
def search(size, marked_count):
    """Dilute the marked amplitude by an active flag before Grover iteration."""
    angle = asin(sqrt(marked_count / size))
    steps = max(0, ceil(pi / (4 * angle) - 0.5 - 1.e-12))
    active = sin(pi / (4 * steps + 2)) / sqrt(marked_count / size)
    assert active <= 1 + 1.e-12
    active = min(active, 1)
    passive = sqrt(max(0., 1 - active**2))
    hadamard = np.array([[1.]])
    while len(hadamard) < size:
        hadamard = np.block([[hadamard, hadamard], [hadamard, -hadamard]])
    assert len(hadamard) == size
    preparation = np.kron([[passive, -active], [active, passive]], hadamard / sqrt(size))
    initial = preparation[:, 0]
    reflection = 2 * np.outer(initial, initial) - np.eye(2 * size)
    return Search(size, steps, preparation, reflection)


@cache
def double_phase(marks):
    """Compute, jointly verify and uncompute both candidate column registers."""
    size = len(marks)
    first = search(size, 2).unitary(marks)
    second = search(size, 1)
    dim = 2 * size
    state = np.zeros((dim, dim))
    reversals = []
    for x in range(dim):
        j = x % size
        reduced = tuple(marked and col != j for col, marked in enumerate(marks))
        unitary = second.unitary(reduced)
        state[x] = first[x, 0] * unitary[:, 0]
        reversals.append(unitary.T)
    assert abs(np.vdot(state, state) - 1) < 1.e-10
    for j, marked in enumerate(marks):
        if marked:
            for k, other in enumerate(marks):
                if other and k != j:
                    state[size + j, size + k] *= -1
    for x, inverse in enumerate(reversals):
        state[x] = inverse @ state[x]
    state = first.T @ state
    reference = float(state[0, 0])
    state[0, 0] = 0
    leakage = float(np.linalg.norm(state))
    return reference, leakage


def outer_masses(lines, size):
    """Outer address probabilities including terminal verification of the predicate."""
    phases = []
    leaks = []
    for i in range(size):
        available = lines[i] if i < len(lines) else ()
        padded = tuple(available) + (False,) * (size - len(available))
        phase, leakage = double_phase(padded)
        assert leakage < 1.e-10 and abs(abs(phase) - 1) < 1.e-10
        phases.append(phase)
        leaks.append(leakage)
    outer = search(size, 1)
    # Keep the computed side phases through every outer reflection.
    diagonal = np.array([1.] * size + phases)
    psi = np.linalg.matrix_power(outer.reflect * diagonal, outer.steps) @ outer.prepare[:, 0]
    assert abs(np.vdot(psi, psi) - 1) < 1.e-9
    detected = np.array([abs(psi[size+i])**2 * (1-phases[i])/2 for i in range(len(lines))])
    detected = np.clip(detected, 0, 1)
    return detected, max(leaks)


def choose_mask(board, rng):
    """Draw two verified outputs; None on either axis returns the full mask.

    The reference simulator reads a materialized matrix. The counted quantum
    circuit accesses signs by controlled entry queries inside the searches.
    """
    n = len(board)
    if n < 2 or any(len(row) != n for row in board):
        raise ValueError("square board of side at least two required")
    size = 1 << (n-1).bit_length()
    axes = (board, tuple(zip(*board)))
    found, masses = [], []
    leakage = 0.
    for lines in axes:
        detected, error = outer_masses(lines, size)
        leakage = max(error, leakage)
        verified = np.append(detected, max(0., 1 - sum(detected)))
        verified /= sum(verified)
        result = int(rng.choice(n+1, p=verified))
        found.append(result if result < n else None)
        masses.append(verified)
    mask = (1 << (n*n)) - 1
    if None not in found:
        mask ^= 1 << (n*found[0] + found[1])
    first, second = search(size, 2), search(size, 1)
    predicate_cost = 2 * (first.steps + second.steps) + 4
    entry_queries = 2 * (second.steps + 1) * predicate_cost
    return mask, masses, leakage, entry_queries
