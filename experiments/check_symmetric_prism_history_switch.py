"""Check complete coherent query histories, all blocks and two actual file laws."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, copysign, prod, sqrt

import numpy as np

from check_delayed_choice_on_four_physical_prism_signs import laws as physical_laws
from delayed_choice_on_symmetric_prism_signs import (
    compile_change, coupling, first_difference, mod_three_laws, rotations,
)


def chains(n):
    # Columns are real orthonormal chain states with k = j, j+1, ..., n-j.
    current = [(0, np.ones((1, 1)))]
    for old in range(n):
        new = []
        for j, v in current:
            d, length = len(v), old-2*j
            high = np.zeros((2*d, length+2))
            high[:d, 0], high[d:, -1] = v[:, 0], v[:, -1]
            low = np.zeros((2*d, length))
            for q, sq in coupling(length):
                c, s = sqrt(1-sq), sqrt(sq)
                high[:d, q], high[d:, q] = c*v[:, q], s*v[:, q-1]
                low[:d, q-1], low[d:, q-1] = -s*v[:, q], c*v[:, q-1]
            new.append((j, high))
            if length:
                new.append((j+1, low))
        current = new
    up = np.zeros((1 << n, 1 << n))
    for w in range(1 << n):
        for bit in range(n):
            if not w >> bit & 1:
                up[w ^ (1 << bit), w] = 1
    for j, v in current:
        raised = up@v
        assert np.max(abs(raised[:, -1])) < 1e-12
        for q in range(n-2*j):
            assert np.max(abs(raised[:, q]-sqrt((q+1)*(n-2*j-q))*v[:, q+1])) < 1e-12
    combined = np.column_stack([v for _, v in current])
    assert np.max(abs(combined.T@combined-np.eye(1 << n))) < 1e-12
    return current


def operate(matrix, gates, inverse):
    for i, signed in (reversed(gates) if inverse else gates):
        if i == 0:
            matrix[0] *= -1
        else:
            c, s = sqrt(1-abs(signed)), copysign(sqrt(abs(signed)), signed)
            if inverse:
                s *= -1
            a, b = matrix[0], matrix[i]
            matrix[0], matrix[i] = c*a-s*b, s*a+c*b


def reflect(matrix, vector):
    gates = list(rotations(vector))
    operate(matrix, gates, True)
    matrix[0] *= -1
    operate(matrix, gates, False)


def explicit_operator(sizes, blocks):
    maps = {}
    for b in blocks:
        matrix = np.eye(len(b.layers))
        for v in b.reflections:
            assert sum(map(abs, v)) == 1
            reflect(matrix, v)
        assert np.max(abs(matrix@matrix-np.eye(len(matrix)))) < 1e-12
        maps[b.start] = matrix
    multiplicities = Counter()
    transform = np.zeros((1 << sum(sizes),)*2)
    for pieces in product(*(chains(n) for n in sizes)):
        js = tuple(j for j, _ in pieces)
        multiplicities[js] += 1
        q = np.ones((1, 1))
        for _, block in pieces:
            q = np.kron(q, block)
        transform += (q@maps[js] if js in maps else q)@q.T
    assert all(multiplicities[b.start] == b.multiplicity for b in blocks)
    assert np.max(abs(transform.T@transform-np.eye(len(transform)))) < 1e-12
    return transform


def raw_law(sizes, law):
    # Block zero occupies the most significant bits in the tensor product.
    out = []
    for bits in product((0, 1), repeat=sum(sizes)):
        layers = tuple(sum(bits[sum(sizes[:i]):sum(sizes[:i+1])]) for i in range(len(sizes)))
        out.append(law.get(layers, Q(0))/prod(comb(n, k) for n, k in zip(sizes, layers, strict=True)))
    assert sum(out) == 1
    return out


def reject(sizes, pair, t):
    try:
        compile_change(sizes, pair, t)
    except ValueError:
        return
    raise AssertionError("accepted a revealing prefix")


def direct(sizes, pair, degree):
    assert sum(first_difference(sizes, pair)) == degree
    n = sum(sizes)
    early = (degree-1)//2
    reject(sizes, pair, early+1)
    distributions = [raw_law(sizes, law) for law in pair]
    delta = [a-b for a, b in zip(*distributions, strict=True)]
    moments = [sum(p*(-1)**((w&s).bit_count()) for w, p in enumerate(delta)) for s in range(1 << n)]
    assert min(s.bit_count() for s, p in enumerate(moments) if p) == degree
    # Next-call interferometer. A mask size <= query count is loaded by phase kickback.
    first = next(s for s in range(1 << n) if s.bit_count() == degree and moments[s])
    left = sum((1 << i) for i in [j for j in range(n) if first >> j & 1][:early+1])
    right = first ^ left
    assert max(left.bit_count(), right.bit_count()) == early+1
    probs = [sum(p for w, p in enumerate(law) if not (w & (left^right)).bit_count() % 2)
             for law in distributions]
    assert probs[0]-probs[1] == moments[first]/2 != 0
    masks = [s for s in range(1 << n) if s.bit_count() <= early]
    assert all(moments[s^t] == 0 for s in masks for t in masks)
    blocks = compile_change(sizes, pair, early)
    change = explicit_operator(sizes, blocks)
    phases = np.array([[(-1)**((w&s).bit_count()) for s in masks] for w in range(1 << n)])
    a, b = [phases*np.sqrt(np.asarray(law, dtype=float))[:, None] for law in distributions]
    assert np.max(abs(change@a-b)) < 1e-12
    assert np.max(abs(change@b-a)) < 1e-12
    assert np.linalg.matrix_rank(a) == sum(v.multiplicity*len(v.reflections) for v in blocks)
    # Continue on that same hidden file with signed interleaving across all caller components.
    rng = np.random.default_rng(535+n)
    weights = rng.normal(size=(len(masks), 8))+1j*rng.normal(size=(len(masks), 8))
    target, actual = b@weights, change@(a@weights)
    for _ in range(n+3):
        mixer, _ = np.linalg.qr(rng.normal(size=(8, 8))+1j*rng.normal(size=(8, 8)))
        queries = rng.integers(0, n+1, size=8)
        toggles = np.array([[(-1)**int((w >> bit) & 1) for bit in queries] for w in range(1 << n)])
        actual, target = (matrix@mixer*toggles for matrix in (actual, target))
        assert np.max(abs(actual-target)) < 1e-11
    return len(masks), len(masks)**2, len(moments), n+3


def real_four():
    # c is bit zero. Tensor order puts the independent last bit at the bottom.
    raw = {i: (i >> 3)^int((i & 1) != (i >> 1 & 1) and (i & 1) != (i >> 2 & 1))
           for i in range(16)}
    priors = physical_laws(raw)
    layerwise = [{}, {}]
    for i, h in raw.items():
        triple, last = (i^14) & 7, (i^14) >> 3
        key = (triple.bit_count(), last)
        mass = Q(1, 4 if triple in (0, 7) else 12)
        layerwise[h][key] = layerwise[h].get(key, 0)+mass
    x = [raw_law((3, 1), measure) for measure in layerwise]
    assert all(x[h][2*((i^14) & 7)+((i^14) >> 3)] > 0 for i, h in raw.items())
    restricted = [{}, {}]
    for h, measure in enumerate(priors):
        for raw_mask, p in measure.items():
            k = (raw_mask^14).bit_count()
            restricted[h][k,] = restricted[h].get((k,), 0)+p
    return [direct((4,), restricted, 3), direct((3, 1), layerwise, 3)]


def xor_product(a, b):
    combined = [{}, {}]
    for i, j in product(range(2), repeat=2):
        for x, p in a[i].items():
            for y, q in b[j].items():
                combined[i^j][x+y] = p*q/2
    return combined


def exact():
    counts = real_four()
    for n in range(1, 9):
        d, laws = mod_three_laws(n)
        assert d == 2*(n//3)+int(n % 3 != 0)
        assert all((k % 3 != 0) == h for h, law in enumerate(laws) for k, in law)
        assert sum(len(law) for law in laws) == n+1
        counts.append(direct((n,), laws, d))
        majority = [{}, {}]
        for k in range(n+1):
            majority[int(2*k > n)][k,] = comb(n, k)
        normalized = [{k: Q(p, sum(law.values())) for k, p in law.items()} for law in majority]
        counts.append(direct((n,), normalized, 1))
    for u, v in ((2, 3), (3, 4), (4, 4)):
        d, a = mod_three_laws(u)
        e, b = mod_three_laws(v)
        counts.append(direct((u, v), xor_product(a, b), d+e))
    print("Host laws, prefix columns, exact Gram pairs, Fourier moments, interleaved calls",
          len(counts), *(sum(k) for k in zip(*counts)), flush=True)


def growing():
    for n in (12, 24, 36):
        d, pair = mod_three_laws(n)
        t = (d-1)//2
        blocks = compile_change((n,), pair, t)
        rank = sum(x.multiplicity*len(x.reflections) for x in blocks)
        assert rank >= comb(n, t)-comb(n, t-1)
        assert rank == sum(comb(n, i) for i in range(t+1))
        bits = max(max(q.numerator.bit_length(), q.denominator.bit_length())
                   for x in blocks for v in x.reflections for _, q in rotations(v))
        print("MOD3 width, degree, hidden calls, history rank, blocks, normals, local gates, bits",
              n, d, t, rank, len(blocks), sum(len(x.reflections) for x in blocks),
              sum(x.two_level_count for x in blocks), bits, flush=True)


if __name__ == "__main__":
    exact()
    growing()
