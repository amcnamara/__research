"""Simulators for a late choice of a file class. Each returns the caller state
together with every disclosed file value, before arbitrary further operations.

These dense arrays test the circuits on small coherent callers. The implementation
costs in the accompanying derivation use address arithmetic and chain rotations.
"""

from itertools import combinations
from math import comb, sqrt

import numpy as np

from check_symmetric_prism_history_switch import chains


def trace_error(x, y):
    """Half the trace norm, computed separately on the classical disclosure records."""
    assert x.shape == y.shape
    for row in (x, y):
        assert np.max(abs(row-row.conj().transpose(0, 2, 1))) < 1e-10
        assert abs(np.trace(row, axis1=1, axis2=2).sum()-1) < 1e-10
    return float(np.abs(np.linalg.eigvalsh(x-y)).sum()/2)


def outer(v):
    return v[:, :, None]*v[:, None, :].conj()


def program_steps(program, queries, vectors):
    """Controlled rank-one reflections. A final zero column codes an idle address."""
    state = np.zeros((len(vectors), len(program)), dtype=complex)
    state[0] = program
    for unitary, addresses in queries:
        state = state@unitary.T
        v = vectors[:, addresses]
        state -= 2*v*np.einsum('ij,ij->j', v.conj(), state)
    return state


def ordinary(program, queries, files):
    """Return normalized pure caller rows, one per explicit file."""
    state = np.tile(np.asarray(program, dtype=complex), (len(files), 1))
    for unitary, addresses in queries:
        state = state@unitary.T
        state *= [[(-1)**((w >> int(pos)) & 1) for pos in addresses] for w in files]
    return state


def marked_laws(program, queries, b):
    """Honest disclosures and a blank prefix for each uniform single-mark arm."""
    empty = outer(ordinary(program, queries, [0]))[0]
    single = outer(ordinary(program, queries, [1 << i for i in range(2*b)]))
    return single.reshape(2, b, *empty.shape)/b, np.broadcast_to(empty, single.shape).reshape(
        2, b, *empty.shape)/b


def provisional(program, queries, b):
    pair = [(1 << i) | (1 << j) for i in range(b) for j in range(b, 2*b)]
    joint = outer(ordinary(program, queries, pair)).reshape(b, b, len(program), len(program))
    return np.stack((joint.sum(axis=1), joint.sum(axis=0)))/(b*b)


def arm(b):
    """Columns are orthonormal possible labels with common first amplitude."""
    u = np.ones(b)/sqrt(b)
    u[0] -= 1
    return np.eye(b)-2*np.outer(u, u)/(u@u)


def shared_vacuum(program, queries, b):
    """Two orthogonal excitation spaces with a common uniform coordinate."""
    base = arm(b)
    frames = np.zeros((2*b-1, 2*b+1))
    frames[0, :2*b] = 1/sqrt(b)
    for h in (0, 1):
        start = 1+h*(b-1)
        frames[start:start+b-1, h*b:(h+1)*b] = base[1:]
    state = program_steps(program, queries, frames)
    out = []
    for h in (0, 1):
        label = frames[:, h*b:(h+1)*b]
        projected = label.T@state
        rejected = state-label@projected
        out.append(outer(projected)+outer(rejected).sum(axis=0)/b)
    return np.asarray(out)


def two_bases(program, queries, b):
    """Only a maximally mixed b-dimensional private register crosses the cut.

    The last tensor coordinate purifies its initial randomness for verification.
    No operational gate reads that coordinate, including the final measurement.
    """
    z = np.arange(b)
    fourier = np.exp((2j*np.pi/b)*np.outer(z, z))/sqrt(b)
    frames = np.column_stack((np.eye(b), fourier, np.zeros(b)))
    state = np.eye(b, dtype=complex)[:, None, :]*program[None, :, None]/sqrt(b)
    for mix, addresses in queries:
        state = np.einsum('ij,ajk->aik', mix, state)
        normals = frames[:, addresses]
        amplitude = np.einsum('ai,aik->ik', normals.conj(), state)
        state -= 2*normals[:, :, None]*amplitude[None, :, :]
    output = []
    for basis in (np.eye(b), fourier):
        disclosed = np.einsum('ia,ajk->ijk', basis.conj().T, state)
        output.append(disclosed@disclosed.conj().transpose(0, 2, 1))
    return np.asarray(output)


def classical_cut(program, queries, b):
    """The chosen arm uses the reflection O1 O0 O1. Retain just arm and index."""
    base = arm(b)
    result = []
    for h in (0, 1):
        frames = np.zeros((b, 2*b+1))
        frames[0, h*b:(h+1)*b] = 2*sqrt(b-1)/b
        frames[1:, h*b:(h+1)*b] = base[1:]*(1-2/b)/sqrt(1-1/b)
        state = program_steps(program, queries, frames)
        result.append(outer(base.T@state))
    return np.asarray([(result[h]+result[1-h].sum(axis=0)/b)/2 for h in (0, 1)])


def uniform_layers(n):
    k = n//2
    assert n == 2*k+1 and k > 0
    return tuple([sum(1 << i for i in indices) for indices in combinations(range(n), l)]
                 for l in (k, k+1))


def chain_coordinates(n, layers, t):
    """Both layers use the same list of coupling paths, keeping just j <= t."""
    k = n//2
    basis = [(j, v) for j, v in chains(n) if j <= t]
    assert len(basis) == comb(n, t)
    return tuple(np.column_stack([v[layer, k+h-j] for j, v in basis])
                 for h, layer in enumerate(layers))


def middle(program, queries, layers, coordinates):
    """Compress each initial layer before forgetting it. Decode on either requested layer."""
    v = [ordinary(program, queries, indices)/sqrt(len(indices)) for indices in layers]
    private = [q.T@z for q, z in zip(coordinates, v, strict=True)]
    for q, z, label in zip(coordinates, v, private, strict=True):
        assert np.max(abs(q@label-z)) < 1e-10
    for h in (0, 1):
        honest = outer(v[h])
        changed = outer(coordinates[h]@private[1-h])
        yield honest, (honest+changed)/2
