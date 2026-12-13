"""Compile an answer change into real rotations on Boolean lattice chains.

All arithmetic that determines the gate list is rational. A signed square is x*abs(x)
for a real amplitude x. The ideal circuit uses square roots of the resulting rationals.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def mod_three_laws(n):
    """Use all weights in their class. Average a linear list of alternating supports."""
    if n < 1:
        raise ValueError("empty file")
    runs = []
    for k in range(n+1):
        if not runs or (runs[-1][0] % 3 == 0) != (k % 3 == 0):
            runs.append([])
        runs[-1].append(k)
    reps = tuple(run[0] for run in runs)
    supports = [reps] + [reps[:i]+(new,)+reps[i+1:]
                         for i, run in enumerate(runs) for new in run[1:]]
    masses = ({}, {})
    for support in supports:
        bary = [Q(1, prod(abs(y-x) for y in support if y != x)) for x in support]
        z = sum(bary[::2])
        assert z == sum(bary[1::2])
        for i, (k, w) in enumerate(zip(support, bary, strict=True)):
            law = masses[i % 2]
            law[k,] = law.get((k,), 0)+w/(z*len(supports))
    return len(runs)-1, masses


def layer_grid(sizes, starts):
    return tuple(product(*(range(j, n-j+1) for n, j in zip(sizes, starts, strict=True))))


def validate(sizes, laws):
    if not sizes or not all(type(n) is int and n > 0 for n in sizes):
        raise ValueError("positive block lengths required")
    if len(laws) != 2 or set(laws[0]).intersection(laws[1]):
        raise ValueError("need two disjoint layer supports")
    for law in laws:
        if sum(law.values()) != 1 or any(not isinstance(p, (int, Q)) or p <= 0
                                         for p in law.values()):
            raise ValueError("positive rational layer probabilities required")
        for k in law:
            if len(k) != len(sizes) or not all(type(i) is int and 0 <= i <= n
                                               for n, i in zip(sizes, k, strict=True)):
                raise ValueError("invalid layer index")


def first_difference(sizes, laws):
    """First differing monomial degree. The stored law is total mass per layer."""
    validate(sizes, laws)
    gap = {k: (-1)**h*p for h, law in enumerate(laws) for k, p in law.items()}
    for d in sorted(layer_grid(sizes, (0,)*len(sizes)), key=sum):
        # The missing product of binomial sizes is positive and independent of h.
        if sum(p*prod(comb(x, y) for x, y in zip(k, d, strict=True))
               for k, p in gap.items()):
            return d
    raise AssertionError("distinct layers must differ")


def signed_weights(values, weights, norm):
    return tuple(v*abs(v)*p/norm for v, p in zip(values, weights, strict=True))


def rotations(signed_squares):
    """Prepare a real column from basis zero. Each tuple encodes a (0,i) rotation.

    The second element is signed sin^2, with nonnegative cosine. At i=0,
    the pair (0,-1) requests a final sign flip of the zero basis state.
    """
    residual = Q(1)
    for i in range(1, len(signed_squares)):
        sq = signed_squares[i]
        if sq:
            assert abs(sq) <= residual
            yield i, sq/residual
            residual -= abs(sq)
    assert residual == abs(signed_squares[0])
    if signed_squares[0] < 0:
        yield 0, Q(-1)


def coupling(n):
    """Recouple one old chain of length n+1 and one bit.

    At the inner new weight q the two old states (q,0),(q-1,1) produce
    the long and short columns with cosine >=0 and sine squared as below.
    """
    return tuple((q, Q(q, n+1)) for q in range(1, n+1))


@dataclass(frozen=True)
class Chain:
    start: tuple
    layers: tuple
    multiplicity: int
    # A tuple of unit normal vectors given as signed squares. Each one gives
    # U^dagger, a phase on zero, U, for the preparation U from rotations().
    reflections: tuple

    @property
    def two_level_count(self):
        return sum(2*len(tuple(rotations(v)))+1 for v in self.reflections)


def chain_weights(sizes, laws, start, layers):
    def scale(k):
        return prod(Q(comb(n-2*j, x-j), comb(n, x))
                    for n, j, x in zip(sizes, start, k, strict=True))
    ratios = tuple(map(scale, layers))
    return tuple(tuple(a*law.get(k, 0) for a, k in zip(ratios, layers, strict=True))
                 for law in laws)


def normals(start, layers, weights, calls):
    """Weighted rational Gram-Schmidt in the common polynomial form."""
    basis = []
    degrees = [tuple(x-j for x, j in zip(k, start, strict=True)) for k in layers]
    for d in sorted(degrees, key=sum):
        if sum(d) > calls-sum(start):
            break
        col = tuple(Q(prod(x**a for x, a in zip(k, d, strict=True))) for k in layers)
        for vals, norm, weighted in basis:
            factor = sum(a*b for a, b in zip(col, weighted, strict=True))/norm
            if factor:
                col = tuple(a-factor*b for a, b in zip(col, vals, strict=True))
        square = tuple(x*x for x in col)
        n0, n1 = (sum(a*b for a, b in zip(square, w, strict=True)) for w in weights)
        if n0 != n1:
            raise AssertionError("moment mismatch")
        if n0:
            weighted = tuple(a*b for a, b in zip(col, weights[0], strict=True))
            basis.append((col, n0, weighted))
            v, u = (signed_weights(col, w, n0) for w in weights)
            assert all(a*b == 0 for a, b in zip(v, u, strict=True))
            yield tuple((a-b)/2 for a, b in zip(v, u, strict=True))


def compile_change(sizes, laws, calls):
    """Return all conditioned reflection blocks. Omitted chains carry the identity."""
    if type(calls) is not int or calls < 0 or 2*calls >= sum(first_difference(sizes, laws)):
        raise ValueError("the chosen prefix is invalid or already reveals information")
    blocks = []
    for j in product(*(range(n//2+1) for n in sizes)):
        if sum(j) > calls:
            continue
        layers = layer_grid(sizes, j)
        w = chain_weights(sizes, laws, j, layers)
        multiplicity = prod(comb(n, i)-(comb(n, i-1) if i else 0)
                            for n, i in zip(sizes, j, strict=True))
        blocks.append(Chain(j, layers, multiplicity, tuple(normals(j, layers, w, calls))))
    return tuple(blocks)
