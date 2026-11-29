"""Finite-random-bit signed triangle rounding with rational Gram feasibility and no SDP oracle."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate, combinations
from math import isqrt


def triangle_edges(triangles):
    names = tuple(sorted({abs(lit) for tri in triangles for lit in tri}))
    index = {v: i for i, v in enumerate(names)}
    weights = Counter()
    for tri in triangles:
        for lit, other in combinations(tri, 2):
            i, j = sorted((index[abs(lit)], index[abs(other)]))
            weights[i, j] += 1 if (lit < 0) == (other < 0) else -1
    return names, weights


def ldlt_or_direction(matrix):
    """A positive LDLᵀ or a rational nonpositive direction of a symmetric input."""
    size = len(matrix)
    lower = [[F(int(i == j)) for j in range(size)] for i in range(size)]
    pivots = []
    for j in range(size):
        pivot = matrix[j][j] - sum(lower[j][k]**2 * pivots[k] for k in range(j))
        if pivot <= 0:
            direction = [F(0)] * size
            direction[j] = F(1)
            for k in reversed(range(j)):
                direction[k] = -sum(lower[i][k]*direction[i] for i in range(k+1, j+1))
            return None, direction
        pivots.append(pivot)
        for i in range(j+1, size):
            cross = sum(lower[i][k]*lower[j][k]*pivots[k] for k in range(j))
            lower[i][j] = (matrix[i][j]-cross)/pivot
    return (lower, pivots), None


def integer_vectors(factor, diagonal, scale=None):
    """Approximate each unit Gram row coordinate within 1/scale using integer square roots."""
    lower, pivots = factor
    if scale is None:
        scale = 1024*(len(pivots)+1)
    vectors = []
    for row in lower:
        vector = []
        for l, pivot in zip(row, pivots):
            square = l*l*pivot*scale**2/diagonal
            magnitude = isqrt(square.numerator // square.denominator)
            vector.append(-magnitude if l < 0 else magnitude)
        vectors.append(tuple(vector))
    return tuple(vectors)


def triangle_gram(triangles):
    """Return bounded-integer rounding vectors on every perfectly feasible triangle system."""
    if not triangles:
        return {}, 0
    names, weights = triangle_edges(triangles)
    n, r = len(names), len(triangles)
    coords = tuple(combinations(range(n), 2))
    epsilon = F(1, 32)
    lattice = 4096 * 64 * (len(coords)+1)
    gram = [[F(i == j) for j in range(n)] for i in range(n)]
    base = F(3, 2) - sum(F(w, 2*r) for (i, j), w in weights.items() if i == j)
    score_normal = {(i, j): -F(w, 2*r) for (i, j), w in weights.items() if i != j and w}
    for step in range(8*32**2*(len(coords)+1)):
        score = base + sum(a*gram[i][j] for (i, j), a in score_normal.items())
        if score < 2-epsilon:
            margin, normal = 2-score, score_normal
        else:
            shifted = [row.copy() for row in gram]
            for i in range(n):
                shifted[i][i] += epsilon
            factor, d = ldlt_or_direction(shifted)
            if factor is not None:
                return dict(zip(names, integer_vectors(factor, 1+epsilon))), step
            norm = sum(x*x for x in d)
            normal = {(i, j): 2*d[i]*d[j]/norm for i, j in coords if d[i] and d[j]}
            margin = -1-sum(a*gram[i][j] for (i, j), a in normal.items())
        norm = sum(a*a for a in normal.values())
        if not norm:
            return None, step
        for (i, j), a in normal.items():
            value = min(F(1), max(F(-1), gram[i][j] + margin*a/norm))
            gram[i][j] = gram[j][i] = F(round(value*lattice), lattice)
    return None, step+1


@lru_cache(maxsize=4)
def normal_quadrature(n):
    """Equal-weight integer quantiles of a finite Gaussian grid, in polynomial bit complexity."""
    mesh = 4096*(n+1)
    limit = mesh*(2+isqrt(2*mesh.bit_length()))
    scale = 16*(limit+1)**3
    denominator = 2*mesh**2
    numerator = denominator-1
    weight, ratio = scale, scale*numerator//denominator
    right = []
    for _ in range(limit):
        weight = weight*ratio//scale
        if not weight:
            break
        right.append(weight)
        ratio = ratio*numerator**2//denominator**2
    cumulative = tuple(accumulate((*reversed(right), scale, *right)))
    quantiles = 1 << (2048*(n+1)-1).bit_length()
    total = cumulative[-1]
    return tuple(bisect_right(cumulative, (2*i+1)*total//(2*quantiles))-len(right)
                 for i in range(quantiles))


def hyperplane_word(vectors, coins):
    """One draw takes n log₂ K unbiased bits on an explicit finite normal grid."""
    if not vectors:
        return {}
    n = len(next(iter(vectors.values())))
    atoms = normal_quadrature(n)
    bits = len(atoms).bit_length()-1
    normal = [atoms[coins.getrandbits(bits)] for _ in range(n)]
    return {v: int(sum(a*b for a, b in zip(row, normal)) < 0) for v, row in vectors.items()}


def conditional_hyperplane(vectors, triangles, atoms=None):
    """Derandomize the finite rounding by exact two-coordinate suffix distributions per edge."""
    if not vectors:
        return {}
    names, signed = triangle_edges(triangles)
    n = len(next(iter(vectors.values())))
    if atoms is None:
        atoms = normal_quadrature(n)
    grid = Counter(atoms)
    if not grid:
        raise ValueError("the hyperplane coordinate distribution must be nonempty")
    values, counts = tuple(grid), tuple(grid.values())
    suffix = {}
    for (u, v), weight in signed.items():
        if u == v or not weight:
            continue
        left, right = vectors[names[u]], vectors[names[v]]
        tables = [{} for _ in range(n+1)]
        tables[n] = {(0, 0): 1}
        for j in reversed(range(1, n)):
            table = Counter()
            for (x, y), number in tables[j+1].items():
                for z, count in zip(values, counts):
                    table[x+left[j]*z, y+right[j]*z] += number*count
            tables[j] = table
        suffix[u, v] = tables
    prefix = [0] * len(names)
    for j in range(n):
        def score(z):
            total = 0
            for (u, v), tables in suffix.items():
                a = prefix[u] + z*vectors[names[u]][j]
                b = prefix[v] + z*vectors[names[v]][j]
                opposite = sum(count for (x, y), count in tables[j+1].items() if ((a+x < 0) != (b+y < 0)))
                total += signed[u, v]*opposite
            return total
        best = max(values, key=score)
        for i, v in enumerate(names):
            prefix[i] += best*vectors[v][j]
    return {v: int(x < 0) for v, x in zip(names, prefix)}
