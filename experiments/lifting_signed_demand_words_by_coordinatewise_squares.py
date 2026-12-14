"""Construct one nonzero old coset using signed equations alone.

Input: one arbitrary point and a basis of the private linear space. The
compact interface accepts actual sparse rows as (index, value) pairs and
ordinary arrays for dense rows. Weight-two corrections can be read first.
"""
from dataclasses import dataclass
from itertools import combinations_with_replacement

import numpy as np


def row_profile(q, matrix):
    """Return U and indices J such that (U A)[:,J] is [I;0]."""
    h, n = matrix.shape
    transform = np.eye(h, dtype=np.int64)
    pivots = []
    for j in range(n):
        i = len(pivots)
        if i == h:
            break
        a = transform @ matrix[:, j] % q
        hits = np.flatnonzero(a[i:])
        if len(hits):
            p = int(hits[0])+i
            transform[[i, p]] = transform[[p, i]]
            a[[i, p]] = a[[p, i]]
            transform[i] = transform[i] * pow(int(a[i]), -1, q) % q
            a[i] = 0
            transform = (transform - a[:, None]*transform[i]) % q
            pivots.append(j)
    return transform, pivots


def expose_pairs(q, rows):
    """Ordinary systematic elimination, including two-pivot corrections."""
    X = np.asarray(rows, dtype=np.int64) % q
    U, indices = row_profile(q, X)
    k = len(indices)
    M = U[:k] @ X % q
    mask = np.ones(X.shape[1], dtype=bool)
    mask[indices] = False
    normalized = {}
    pairs, rest = [], []
    for row in M:
        nz = np.flatnonzero(row)
        if len(nz) <= 2:
            pairs.append(tuple((int(j), int(row[j])) for j in nz))
            continue
        v = row[mask]
        lead = int(v[np.flatnonzero(v)[0]])
        name = bytes((v*pow(lead, -1, q) % q).astype(np.uint8))
        if name in normalized:
            r, a = normalized[name]
            diff = (row-r*(lead*pow(a, -1, q) % q)) % q
            supp = np.flatnonzero(diff)
            assert len(supp) == 2
            pairs.append(tuple((int(j), int(diff[j])) for j in supp))
        else:
            normalized[name] = row, lead
            rest.append(row)
    return pairs+rest


def products(q, R):
    return np.vstack([np.ones(R.shape[1], dtype=np.int64)] + [
        R[i]*R[j] % q for i, j in combinations_with_replacement(range(len(R)), 2)])


@dataclass(frozen=True)
class Repaired:
    word: np.ndarray
    coefficients: np.ndarray
    rank: int
    ambiguities: int
    omitted: int
    moves: int


def compact_lift(q, x, rows):
    """Try quadratic linearization, then preserve the coset during each repair.

    Success is checked even if some mixed terms are not independent. For
    an arbitrary unsimplified dense basis call lift() instead.
    """
    x = np.asarray(x, dtype=np.int64) % q
    dense, moves = [], []
    mask = np.ones(len(x), dtype=bool)
    for row in rows:
        if isinstance(row, np.ndarray):
            dense.append(row)
        else:
            pairs = tuple((int(j), int(a) % q) for j, a in row)
            if (not 1 <= len(pairs) <= 2 or len(dict(pairs)) != len(pairs)
                    or any(j < 0 or j >= len(x) or not a for j, a in pairs)):
                raise ValueError("invalid short correction")
            moves.append(pairs)
            mask[[j for j, _ in pairs]] = False
    X = np.asarray(dense, dtype=np.int64) % q
    if not len(dense) or X.shape[1] != len(x):
        raise ValueError("missing table rows")
    R, y = X[:, mask], x[mask]
    mixed = 2*y*R % q
    M = np.vstack((mixed, products(q, R)))
    U, cols = row_profile(q, M)
    rank = len(cols)
    # Find one moment solution. Null vectors may differ on pure products.
    coeff = (-(y[cols]**2) @ U[:rank]) % q
    if np.any((coeff @ M + y**2) % q):
        raise ValueError("no square completion")
    linear = coeff[:len(X)]
    defect = len(row_profile(q, U[rank:, :len(X)])[1])
    out = (x + linear @ X) % q
    if np.any(out[mask] == 0):
        raise ValueError("tail support unresolved")
    used = 0
    for pair in moves:
        if all(out[j] for j, _ in pair):
            continue
        scale = next(c for c in range(1, q)
                     if all((out[j]+c*a) % q for j, a in pair))
        for j, a in pair:
            out[j] = (out[j]+scale*a) % q
        used += 1
    assert np.all(out != 0)
    return Repaired(out, linear, rank, defect, len(x)-int(mask.sum()), used)


def lift(q, base, private):
    return compact_lift(q, base, expose_pairs(q, private))
