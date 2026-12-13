"""Reversible compression of all caller histories and the four-sign memory boundary."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

import numpy as np

from check_symmetric_prism_history_switch import chains, operate, raw_law
from delayed_choice_on_symmetric_prism_signs import (
    compile_change, first_difference, mod_three_laws, rotations,
)


def suffixes(n, j, height):
    """Ballot count when j short branches remain among n couplings."""
    if j < 0 or j > n or height+n < 2*j or height < 0:
        return 0
    return comb(n, j)-(comb(n, j-height-1) if j > height else 0)


def encode(path):
    n, j, height, rank = len(path), sum(path), 0, 0
    for bit in path:
        n -= 1
        if bit:
            rank += suffixes(n, j, height+1)
            height -= 1
            j -= 1
            assert height >= 0
        else:
            height += 1
    return rank


def decode(n, j, rank):
    if not 0 <= rank < suffixes(n, j, 0):
        raise ValueError("invalid path rank")
    height = 0
    path = []
    for k in reversed(range(n)):
        count = suffixes(k, j, height+1)
        if rank < count:
            height += 1
            path.append(0)
        else:
            rank -= count
            j -= 1
            height -= 1
            path.append(1)
    assert rank == j == 0
    return tuple(path)


def code_tests():
    tests = 0
    for n in range(1, 13):
        found = [0]*(1+n//2)
        for path in product((0, 1), repeat=n):
            if any(2*sum(path[:i]) > i for i in range(1, n+1)):
                continue
            j = sum(path)
            assert encode(path) == found[j]
            assert decode(n, j, found[j]) == path
            found[j] += 1
            tests += 1
        assert found == [suffixes(n, j, 0) for j in range(len(found))]
    for n in (31, 100, 1024):
        for j in range(0, n//2+1, 17):
            count = suffixes(n, j, 0)
            for r in (0, count//2, count-1):
                assert encode(decode(n, j, r)) == r
                tests += 1
    return tests


def transfer(layers, labels, b, law, h):
    """Exchange the two orthogonal lists by literal prepared-state transpositions."""
    for label, normal in enumerate(b.reflections):
        vec = tuple((2 if not h else -2)*x if key in law else Q(0)
                    for x, key in zip(normal, b.layers, strict=True))
        gates = tuple(rotations(vec))
        operate(layers, gates, True)
        layers[0], labels[label] = labels[label].copy(), layers[0].copy()
        operate(layers, gates, False)


def compress(n):
    d, laws = mod_three_laws(n)
    t = (d-1)//2
    masks = [s for s in range(1 << n) if s.bit_count() <= t]
    characters = np.array([[(-1)**((w&s).bit_count()) for s in masks] for w in range(1 << n)])
    u, v = [characters*np.sqrt(np.array(raw_law((n,), law), dtype=float))[:, None]
            for law in laws]
    blocks = {b.start[0]: b for b in compile_change((n,), laws, t)}
    assert sum(len(b.reflections)*b.multiplicity for b in blocks.values()) == len(masks)
    bases = chains(n)
    packed = np.zeros((len(masks), len(masks)))
    at = 0
    for j, matrix in bases:
        layers = matrix.T@u
        if j in blocks:
            block = blocks[j]
            labels = packed[at:at+len(block.reflections)]
            transfer(layers, labels, block, laws[0], 0)
            at += len(labels)
        assert np.max(abs(layers)) < 1e-12
    assert at == len(masks)
    assert np.max(abs(packed.T@packed-u.T@u)) < 1e-12
    for h, ref in enumerate((u, v)):
        out = np.zeros_like(ref)
        at = 0
        for j, matrix in bases:
            if j in blocks:
                block = blocks[j]
                labels = packed[at:at+len(block.reflections)].copy()
                layers = np.zeros((len(block.layers), len(masks)))
                transfer(layers, labels, block, laws[h], h)
                at += len(labels)
                assert np.max(abs(labels)) < 1e-12
                out += matrix@layers
        assert np.max(abs(out-ref)) < 1e-12
    return len(masks)


def rank(points):
    """Rational rank of the actual one-query character vectors."""
    pivots = {}
    for x in points:
        v = [Q(1)]+[Q((-1)**bit) for bit in x]
        for i, a in enumerate(v):
            if a:
                if i not in pivots:
                    pivots[i] = [x/a for x in v]
                    break
                v[:] = [x-a*y for x, y in zip(v, pivots[i], strict=True)]
    return len(pivots)


def small():
    triple = list(product(range(2), repeat=3))
    cube = list(product(range(2), repeat=4))
    free = lambda x: x[3]^int(len(set(x[:3])) > 1)
    full = {x: Q(1, 4 if len(set(x[:3])) == 1 else 12) for x in cube}
    sparse = {x: Q(1, 3 if sum(x) in (0, 4) else 6) for x in cube if sum(x) != 2}
    for pair in (full, sparse):
        for h in range(2):
            support = [x for x in pair if free(x) == h]
            assert sum(pair[x] for x in support) == 1 and rank(support) == 5
        for r in range(3):
            for mask in combinations(range(4), r):
                assert sum(p*(-1)**(free(x)+sum(x[j] for j in mask))
                           for x, p in pair.items()) == 0
    for omitted in range(4):
        allowed = []
        for mask in range(256):
            points = [x[:omitted]+(mask >> i & 1,)+x[omitted:] for i, x in enumerate(triple)]
            if rank(points) == 4:
                allowed.append(mask)
        assert len(allowed) == 8
        assert sorted(allowed) == [0, 15, 51, 85, 170, 204, 240, 255]
    all_sets = set()
    for omit in range(4):
        for mask in allowed:
            sets = tuple(x[:omit]+(mask >> i & 1,)+x[omit:] for i, x in enumerate(triple))
            parity = [sum(x) % 2 for x in triple]
            assert len({p^int(sum(x) % 3 != 0) for p, x in zip(parity, sets, strict=True)}) > 1
            if len({p^free(x) for p, x in zip(parity, sets, strict=True)}) == 1:
                all_sets.add(tuple(sorted(sets)))
    assert len(all_sets) == 3
    for patch in all_sets:
        assert any(x not in sparse for x in patch)
        assert any(all(x[i] == x[j] for x in patch) for i, j in combinations(range(3), 2))
        for h in range(2):
            assert rank(x for x in patch if free(x) == h) == 4
    assert all(full[x] == sum(Q(x in patch, 12) for patch in all_sets) for x in cube)
    # A mixture of these conditional laws yields the full pair with one common classical label.
    print("Fourth-coordinate tables, rank-four representations, compatible supports, sparse supports",
          4*256, 4*len(allowed), len(all_sets), sum(set(patch) <= sparse.keys() for patch in all_sets))


def parity():
    for t in range(1, 6):
        n = 2*t+1
        laws = tuple({(w,): Q(comb(n, w), 1 << (n-1)) for w in range(h, n+1, 2)}
                     for h in range(2))
        assert first_difference((n,), laws) == (n,)
        blocks = compile_change((n,), laws, t)
        assert sum(len(b.reflections)*b.multiplicity for b in blocks) == 4**t
    print("Parity residual costs equal 4^t through", t)


if __name__ == "__main__":
    small()
    parity()
    print("Ballot paths and compressed history columns", code_tests(),
          sum(compress(n) for n in range(1, 9)))
