"""Singularity versus multiplicity on the actual public border operators."""

from functools import reduce
from operator import xor

from checking_noncommuting_borders_on_overlapping_selector_rows import FALSE
from reading_a_public_pair_after_scalar_rank_rejections import Field, kernel
from surviving_public_selector_monomials import apply, avoid, forbid, macaulay, matrices


def rank(columns):
    seen = {}
    for x in columns:
        while x:
            i = x.bit_length()
            if i not in seen:
                seen[i] = x
                break
            x ^= seen[i]
    return len(seen)


def pencil(mats, t):
    """Binary tag t includes a constant bit."""
    size = len(mats[0])
    return [reduce(xor, (a[j] for i,a in enumerate(mats, 1) if t >> i & 1),
                   (t & 1) << j) for j in range(size)]


def mult(a):
    """Algebraic multiplicity of zero by powering to the stable kernel."""
    while True:
        b = [apply(a, x) for x in a]
        r = rank(a)
        if rank(b) == r:
            return len(a)-r
        a = b


def tables(n, eqs, d):
    rows = macaulay(n, eqs, d)
    base = avoid(n, rows, 1 << n)
    return matrices(n, rows, base)


def check(n, eqs, d):
    mats = tables(n, eqs, d)
    size = len(mats[0])
    refused = {t for t in range(2 << n) if rank(pencil(mats, t ^ 1)) == size}
    field = Field(64)
    beta, dim, pool = kernel(field, n+1, lambda x: x not in refused, 256)
    multiplicity = [mult(pencil(mats, t)) for t in range(2 << n)]
    # The signed score is normalized by size. Test every normalized coefficient
    # vector on this small example, before validating any solution.
    counts = {t:0 for t in range(2 << n)}
    for a in range(field.q):
        for h in range(field.q):
            counts[field.form(a,h,n+1)] += 1
    scores = {x:sum(k*(multiplicity[t]-multiplicity[t^1])*
                    (-1)**(((2*x+1) & t).bit_count() % 2)
                    for t,k in counts.items()) for x in range(1 << n)}
    listed = {x for x,s in scores.items() if s >= field.q**2}

    def valid(x):
        return all(sum((x&u) == u for u in f) % 2 == 0 for f in eqs)

    actual = {x for x in range(1 << n) if valid(x)}
    assert {x >> 1 for x in pool if x & 1 and valid(x >> 1)} == actual
    assert {x for x in listed if valid(x)} == actual
    print("n, basis, refused, beta, dimension, listed, genuine",
          n, size, sorted(refused), beta, dim, sorted(listed), sorted(actual))
    return refused, dim, listed


def path(k):
    return ([{(1<<i)|(1<<j)} for i in range(3*k) for j in range(i) if i//3!=j//3] +
            [f for i in range(0,3*k,3) for f in ({3<<i},{6<<i,4<<i})])


def triangular(k):
    mats = tables(3*k, path(k), 2)
    size = len(mats[0])
    expected = {0} | {s << (3*i) for i in range(k) for s in (1,2,6,5)}
    assert size == len(expected) == 4*k+1
    assert all(col % (1 << i) == 0 for m in mats for i,col in enumerate(m))
    diag = {sum(((a[j] >> j)&1) << i for i,a in enumerate(mats)) for j in range(size)}
    genuine = {0} | {s << (3*i) for i in range(k) for s in (1,2,6)}
    assert diag == expected
    assert rank(2*x+1 for x in genuine) == 3*k+1
    print("blocks, diagonal count", k, size)


def nonsplit():
    # Both variable matrices kill the first coordinate. The first left
    # eigenvector therefore has the normalized label (1,0,0).
    mats = [[0, 2, 6], [0, 6, 4]]
    assert all(not (v & 1) for matrix in mats for v in matrix)
    scores = []
    for t in range(8):
        value = mult(pencil(mats, t)) - mult(pencil(mats, t ^ 1))
        assert value == sum((-1)**((x & t).bit_count() % 2) for x in (3,5,7))
        scores.append(value)
    spectrum = [sum(value * (-1)**((x & t).bit_count() % 2)
                    for t,value in enumerate(scores)) for x in (1,3,5,7)]
    assert spectrum == [0,8,8,8]
    print("nonsplit character sums", spectrum)


if __name__ == "__main__":
    assert check(3, path(1), 2) == ({0}, 4, {0,1,2,5,6})
    assert check(6, [forbid(x, s ^ x) for s,x in FALSE], 3)[:2] == ({0,20}, 6)
    for k in (1,2,4,8,16):
        triangular(k)
    nonsplit()
