"""Nonlinear dimension of parity probes on maximal trial activations.
The supplied probe list may include both branches of an adaptive test.
Coordinates 0..n-1 are the DIMACS names 2..n+1, with name 1 pinned.
ANF polynomials are sets of square-free monomial masks.
"""

from itertools import combinations

from weighted_cut_paths_in_a_planted_tseitin_test import bits


def permission(clause, mark):
    """Algebraic normal form of the violation indicator with trial fixed."""
    terms = frozenset([0])
    for lit in clause:
        if abs(lit) == 1:
            if mark == int(lit > 0):
                return frozenset()
        else:
            x = 1 << (abs(lit) - 2)
            products = frozenset(t | x for t in terms)
            terms = (products ^ terms) if lit > 0 else products
    return terms


def read_probe(p, mask, mark, *, activations=False):
    """Receive exactly a subset of numbered proper signed clause slots."""
    if mark not in (0, 1) or mask < 0 or mask.bit_length() > len(p.clauses):
        raise ValueError("probe outside public chart")
    ans = frozenset([0]) if activations and mask.bit_count() % 2 else frozenset()
    for j in bits(mask):
        ans ^= permission(p.clauses[j], mark)
    return ans


def at(f, x):
    return sum(1 for c in f if c & x == c) % 2


def split(probes):
    """Basis in the quotient by affine functions, cubic pivots first.
    Quadratic pivots include cancellations between different cubics.
    """
    pivots = {}
    for f in probes:
        v = frozenset(c for c in f if c.bit_count() >= 2)
        while v:
            p = max(v, key=lambda t: (t.bit_count(), t))
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return tuple([v for p, v in pivots.items() if p.bit_count() == d] for d in (2, 3))


def systematic(vectors):
    """Put a direction list in systematic form. Return pivot -> direction."""
    rows = {}
    for w in vectors:
        for j, u in rows.items():
            if w >> j & 1:
                w ^= u
        if w:
            p = (w & -w).bit_length() - 1
            rows = {j: u ^ w if u >> p & 1 else u for j, u in rows.items()}
            rows[p] = w
    return rows


def restrict(origin, chart, value):
    """The original bit at each pivot is the actual requested bit."""
    x = origin
    for j, (p, u) in enumerate(chart.items()):
        if ((origin >> p) ^ (value >> j)) & 1:
            x ^= u
    return x


def kernel(basis, linear):
    """Zero subspace of the given homogeneous linear tests on basis."""
    pivots = {}
    free = []
    for v in basis:
        y = sum(f(v) << j for j, f in enumerate(linear))
        while y:
            b = y & -y
            if b not in pivots:
                pivots[b] = (v, y)
                break
            u, z = pivots[b]
            v ^= u
            y ^= z
        if not y:
            free.append(v)
    return free


def affine_part(family, tests):
    """Restrict tests of degree at most two to a common linear reading.
    Each test must vanish at the origin. Greedy orthogonalization is used.
    """
    result = []
    possible = family
    while possible:
        v = possible[0]
        result.append(v)
        forms = [lambda x, f=f, v=v: f(x) ^ f(v) ^ f(x ^ v) for f in tests]
        possible = kernel(possible[1:], forms)
    assert len(result) * (len(tests) + 1) >= len(family)
    return result


def derivative(f, x, u):
    return at(f, x) ^ at(f, x ^ u)


def differences(f, o, u):
    return lambda v: derivative(f, o, u) ^ derivative(f, o ^ v, u)


def third(f, o, u, w):
    a = differences(f, o, u)
    b = differences(f, o ^ w, u)
    return lambda v: a(v) ^ b(v)


def extend(quadratic, cubic, origin, dirs, complement, *, enumerate_all=False):
    """Extend in a direct complement to the current flat. In exact mode
    exhaust only the residual linear kernel for the small comparison.
    """
    linear = [differences(f, origin, u) for f in quadratic for u in dirs]
    linear.extend(third(f, origin, u, w) for f in cubic for u, w in combinations(dirs, 2))
    candidates = kernel(complement, linear)
    low = [differences(f, origin, u) for f in cubic for u in dirs]
    if not low:
        return next(iter(candidates), None)
    if enumerate_all:
        all_vectors = [0]
        for v in candidates:
            all_vectors.extend([x ^ v for x in all_vectors])
        return next((v for v in all_vectors[1:] if not any(f(v) for f in low)), None)
    flat = affine_part(candidates, low)
    return next(iter(kernel(flat, low)), None)


def price(a, b, k, *, enumerate_all=False):
    q = b * k
    return k + a * k + b * (k * (k - 1) // 2) + (2 * q if enumerate_all else q * (q + 1))


def grow(n, probes, origin=0, *, enumerate_all=False):
    probes = tuple(probes)
    quadratic, cubic = split(probes)
    if not 0 <= origin < 1 << n or any(c >= 1 << n for f in probes for c in f):
        raise ValueError("unknown input")
    dirs = []
    while True:
        chart = systematic(dirs)
        k = len(dirs)
        assert len(chart) == k
        comp = [1 << i for i in range(n) if i not in chart]
        new = extend(quadratic, cubic, origin, dirs, comp, enumerate_all=enumerate_all)
        if new is None:
            assert n <= price(len(quadratic), len(cubic), k, enumerate_all=enumerate_all)
            return chart
        dirs.append(new)


def affine_test(f, origin, chart):
    """Induced parity and constant. Caller supplies an affine restriction."""
    z = restrict(origin, chart, 0)
    mask = sum((at(f, restrict(origin, chart, 1 << i)) ^ at(f, z)) << i for i in range(len(chart)))
    return mask, at(f, z)
