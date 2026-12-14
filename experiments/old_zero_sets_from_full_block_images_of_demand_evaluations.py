"""Old projections modulo scale in each public block.

Input: two homogeneous kernels, represented by checks. The evaluation order
and the set of old-zero positions at each prime are public. The received
internal block bases may be arbitrary, independently in the two arms.
"""
from dataclasses import dataclass
from itertools import islice

from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, dot, units


def span(q, rows, width):
    return basis(q, basis(q, rows, width), width)


def images(q, checks, blocks, m, s, count):
    """Span all block-linear images of these evaluation rows in the kernel."""
    layer = Layer(q, blocks, units(s), (count+s-1)//s)
    rows = tuple(islice(layer.polynomial_rows(), count))
    n = blocks*m
    constraints = (tuple(h[i]*x for i in range(n) for x in row[i//m])
                   for row in rows for h in checks)
    maps = basis(q, constraints, n*s)

    def words():
        for a in maps:
            matrix = [a[k*s:(k+1)*s] for k in range(n)]
            for row in rows:
                yield tuple(dot(r, row[i//m]) % q for i, r in enumerate(matrix))

    return len(maps), span(q, words(), n)


def reduction(q, words, n):
    """Row operations on words with attached outputs. Reject incompatible labels."""
    out = {}
    for w in words:
        v = list(w)
        for j, x in enumerate(v):
            if x % q:
                if j >= n:
                    raise ValueError("projections disagree on the intersection")
                if j not in out:
                    c = pow(x, -1, q)
                    out[j] = tuple(c*z % q for z in v)
                    break
                for i, z in enumerate(out[j]):
                    v[i] = (v[i]-x*z) % q
    return tuple(sorted(out.items()))


@dataclass(frozen=True)
class OldQuotient:
    q: int
    blocks: int
    m: int
    pivots: tuple
    old: tuple
    new: tuple
    map_dimensions: tuple
    image_dimensions: tuple

    def project(self, supplied):
        n = self.m*self.blocks
        if len(supplied) != n:
            raise ValueError("wrong block count")
        v = list(supplied)+[0]*self.blocks
        for p, row in self.pivots:
            if v[p] % self.q:
                v = [(a-v[p]*b) % self.q for a, b in zip(v, row)]
        if any(z % self.q for z in v[:n]):
            raise ValueError("supplied vector is outside the kernel")
        return tuple(-z % self.q for z in v[n:])


def recover(q, checks, blocks, m, local_dim, lower_size, lower_degree, zero_blocks):
    """Only dimensions and order, no inner code, multiplier or graph description."""
    n = blocks*m
    H = tuple(tuple(h) for h in checks)
    zero_blocks = frozenset(zero_blocks)
    if not zero_blocks <= set(range(blocks)):
        raise ValueError("bad public zero blocks")
    kdim = len(basis(q, H, n))
    for i in range(0, n, m):
        if len(basis(q, (h[i:i+m] for h in H), m)) != local_dim:
            raise ValueError("a single block has unexpected private dimension")
    live = tuple(j for j in range(n) if j//m not in zero_blocks)
    W = []
    for short in basis(q, (tuple(h[j] for j in live) for h in H), len(live)):
        row = [0]*n
        for j, x in zip(live, short):
            row[j] = x
        W.append(tuple(row))
    old_dim = len(W)-(blocks-len(zero_blocks))*local_dim
    lo_count = lower_size*lower_degree
    hi_size = m-local_dim-lower_size
    hi_count = kdim-old_dim-local_dim*blocks-lo_count
    if old_dim < 0 or hi_size <= 1 or hi_count < hi_size:
        raise ValueError("incompatible dimensions")
    a, lo = images(q, H, blocks, m, lower_size, lo_count)
    b, hi = images(q, H, blocks, m, hi_size, hi_count)
    new = span(q, lo+hi, n)
    if len(new) != kdim-old_dim:
        raise ValueError("unexpected image dimension")

    # A local functional vanishing on every word supported in this block.
    # Use a nonzero one on the shortened projection whenever possible.
    functionals = []
    for j in range(0, n, m):
        f = next((h[j:j+m] for h in H
                  if any(dot(h[j:j+m], w[j:j+m]) % q for w in W)), (0,)*m)
        functionals.append(f)
    labels = [tuple(dot(f, w[i*m:i*m+m]) % q for i, f in enumerate(functionals))
              for w in W]
    old = span(q, labels, blocks)
    pivots = reduction(q, [r+(0,)*blocks for r in new] +
                       [w+label for w, label in zip(W, labels)], n)
    if len(pivots) != kdim or len(old) != old_dim:
        raise ValueError("failed quotient dimension check")
    return OldQuotient(q, blocks, m, pivots, old, new, (a, b), (len(lo), len(hi)))


def joint_zeros(quotients, words):
    """Return the positions where both supplied OLD components vanish."""
    left, right = (quotients[q].project(words[q]) for q in (3, 5))
    return tuple(i for i, (x, y) in enumerate(zip(left, right, strict=True))
                 if not x and not y)
