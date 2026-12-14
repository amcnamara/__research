"""Read the old graph from two scrambled systematic check streams.

Each triple (p, js, xs) is one sparse *input column* of a systematic
check matrix. It encodes x[j] = sum_p x[p] M[p,j] on nonpivot positions,
together with M[p,p]=1. The sequence need not name a single original block.
"""
from dataclasses import dataclass

import numpy as np

from deterministic_common_zeros_from_irreducible_quadratics import sizes
from joint_cover_on_reindexed_demand_checks import basis
from reading_a_coloring_from_scaled_demand_quotients import chart_from_rays


def width(n, c):
    """The published exponent and length suffice to infer the block length."""
    lo, hi = 1, n
    while lo <= hi:
        mid = (lo+hi)//2
        _, m, full = sizes(mid, c)
        if full == n:
            return m
        if full < n:
            lo = mid+1
        else:
            hi = mid-1
    raise ValueError("incompatible production length")


def systematic(q, H):
    """Ordinary dense entrance, for any row basis at the received length."""
    n = len(H[0])
    kernel = basis(q, H, n)
    pivot = {}
    for j, col in enumerate(zip(*kernel)):
        only = [i for i, x in enumerate(col) if x]
        if len(only) == 1 and col[only[0]] == 1:
            pivot.setdefault(only[0], j)
    for i, row in enumerate(kernel):
        v = np.asarray(row, dtype=np.uint8)
        js = np.flatnonzero(v)
        yield pivot[i], js, v[js]


@dataclass(frozen=True)
class Observed:
    q: int
    labels: np.ndarray
    names: tuple
    values: tuple
    long: int
    terms: int
    class_sizes: tuple

    def realize(self, sequence):
        names = [self.names[i] for i in sequence]
        rays = {v: i for i, v in enumerate(names)}
        if len(rays) != len(self.names):
            raise ValueError("incorrect alignment length")
        labels = dict(zip(names, (self.values[i] for i in sequence)))
        return chart_from_rays(self.q, len(names[0])+1, rays, labels, 0)[0]


def observe(q, columns, received, *, c=1, scaled=False, decompose=False):
    w = np.asarray(received)
    n = len(w)
    m = 32600 if scaled else width(n, c)
    if q not in (3, 5) or n % m or w.dtype.kind not in "iu" or w.min() < 0 or w.max() >= q:
        raise ValueError("wrong check dimensions or word")
    pivots = []
    use = np.zeros(n, dtype=np.int64)
    predicted = np.zeros(n, dtype=np.uint8)
    leaders = []
    private = []
    sizes_seen = []
    amplitudes = []
    supports = []
    terms = 0
    for p, js, xs in columns:
        # One row of the systematic kernel basis, sorted by received name.
        if (len(js) != len(xs) or not len(js) or js[0] < 0 or js[-1] >= n or
                np.any(js[1:] <= js[:-1]) or xs.min() <= 0 or xs.max() >= q):
            raise ValueError("malformed sparse column")
        j = int(np.searchsorted(js, p))
        if j == len(js) or js[j] != p or xs[j] != 1:
            raise ValueError("missing pivot")
        pivots.append(p)
        use[js] += 1
        predicted[js] = (predicted[js] + int(w[p])*xs) % q
        terms += len(js)
        if len(js) <= m:
            if decompose:
                private.append((p, js, xs))
            continue
        row = np.zeros(n, dtype=np.uint8)
        row[js] = xs
        support = int.from_bytes(np.packbits(row), "big")
        for k, leader in enumerate(leaders):
            if (support ^ supports[k]).bit_count() > m:
                continue
            # Test weight(row - a*leader) exactly. At a common nonzero
            # coordinate one entry is saved, two if values cancel.
            y = leader[js]
            base = (support | supports[k]).bit_count()
            a = next((a for a in range(1, q)
                      if base - np.count_nonzero(xs == (a*y % q)) <= m), None)
            if a is not None:
                if decompose:
                    diff = (row + q - a*leader % q) % q
                    ids = np.flatnonzero(diff)
                    private.append((p, ids, diff[ids]))
                amplitudes[k] = (amplitudes[k]+a*int(w[p])) % q
                sizes_seen[k] += 1
                break
        else:
            leaders.append(row)
            supports.append(support)
            amplitudes.append(int(w[p]))
            sizes_seen.append(1)

    if len(set(pivots)) != len(pivots) or 100*len(pivots) != n or np.any(use[pivots] != 1):
        raise ValueError("not a systematic matrix of the promised rank")
    if not np.array_equal(predicted, w):
        raise ValueError("supplied word fails a received check")
    # Normalize each physical column of the retained rows. Zero is absent.
    norm = np.zeros(n, dtype=np.uint8)
    inv = np.array([0]+[pow(i, -1, q) for i in range(1, q)], dtype=np.uint8)
    for row in leaders:
        unscaled = norm == 0
        norm[unscaled] = inv[row[unscaled]]
    if not leaders:
        raise ValueError("no graphic direction")
    if q**len(leaders) <= 2**63-1:
        # Packed path at the two test sizes.
        key = np.zeros(n, dtype=np.int64)
        for row in reversed(leaders):
            key *= q
            key += (row*norm) % q
        vals, codes = np.unique(key, return_inverse=True)
        names = [tuple(int(k)//q**i % q for i in range(len(leaders))) for k in vals]
    else:
        normalized = np.stack([(row*norm) % q for row in leaders], axis=1)
        vals, codes = np.unique(normalized, return_inverse=True, axis=0)
        names = [tuple(map(int, v)) for v in vals]
    if not any(names[0]):
        del names[0]
        codes = codes-1
    if len(names)*m != n or len(basis(q, names, len(leaders))):
        raise ValueError("incorrect projected graph rank or size")
    readings = tuple(sum(a*b for a, b in zip(name, amplitudes)) % q for name in names)
    result = Observed(q, codes.reshape(-1), tuple(names), readings,
                      sum(sizes_seen), terms, tuple(sorted(sizes_seen)))
    return (result, tuple(leaders), private) if decompose else result


def correspondence(left, right):
    if left.q != 3 or right.q != 5 or len(left.labels) != len(right.labels):
        raise ValueError("unpaired primes or lengths")
    live = (left.labels >= 0) & (right.labels >= 0)
    d = len(left.names)
    codes, counts = np.unique(d*left.labels[live]+right.labels[live], return_counts=True)
    if (len(right.names) != d or len(codes) != d or
            set(codes//d) != set(range(d)) or set(codes % d) != set(range(d))):
        raise ValueError("inconsistent or missing partner")
    return tuple(map(int, codes % d)), tuple(map(int, counts))


def color(left, right, alignment):
    a = left.realize(range(len(left.names)))
    b = right.realize(alignment)
    if a.edges != b.edges:
        raise ValueError("inconsistent triangles")
    joint = tuple(zip(a.values, b.values, strict=True))
    if any(joint[u] == joint[v] for u, v in a.edges.values()):
        raise ValueError("the proposed pairing leaves an edge uncovered")
    vertices = tuple(i for i in range(len(joint)) if i not in a.universal[:12])
    edges = tuple((i, j) for i, j in a.edges.values() if i in vertices and j in vertices)
    palette = sorted({joint[i] for i in vertices})
    out = {v: palette.index(joint[v]) for v in vertices}
    if len(palette) > 3 or any(out[i] == out[j] for i, j in edges):
        raise ValueError("no proper coloring")
    return a.edges, joint, out, edges


def read_cover(H3, H5, x, y, c=1):
    """Dense raw check matrices and word pair at the production parameters."""
    if len(x) != len(y) or not all(a or b for a, b in zip(x, y)):
        raise ValueError("not a physical cover")
    left = observe(3, systematic(3, H3), x, c=c)
    right = observe(5, systematic(5, H5), y, c=c)
    return color(left, right, correspondence(left, right)[0])
