"""Check three exact decisions on the same small algebra over Gaussian rationals.

No numerical eigenvectors or comparisons of approximate probabilities.
Only the comparison calls at the end of each control use the original solver.
Python 3 with SymPy 1.14.
"""
from sympy import QQ_I, I, Matrix, Rational as Q, diag, eye, kronecker_product, zeros

import deciding_perfect_play_by_two_trace_tests as original


def clean(a):
    return a.applyfunc(lambda x: x.expand(complex=True))


def blocks(slices):
    n = sum((v.H*v).trace() for v in slices).expand(complex=True)
    return {(i, j): clean(x*y.H/n)
            for i, x in enumerate(slices) for j, y in enumerate(slices)}


def mean(t):
    return sum((x for (i, j), x in t.items() if i == j), zeros(t[0, 0].rows))


def support(h):
    # p is the nonzero spectrum polynomial with multiplicities.
    c = h.charpoly().all_coeffs()
    while not c[-1]:
        c.pop()
    n, r = h.rows, len(c)-1
    assert r
    q = zeros(n)
    for v in c[:-1]:
        q = clean(q*h + v*eye(n))
    proj = clean(-q*h/c[-1])
    plus = clean(-q*proj/c[-1])
    assert clean(h*plus) == proj == proj.H
    assert clean(proj*h) == h and clean(proj*plus) == plus
    assert proj.trace() == r
    return r, proj, plus


def times(x, y):
    return tuple(clean(a*b) for a, b in zip(x, y, strict=True))


def basis(rows):
    # Keep actual pairs, never the row reductions. One pass by pivot columns.
    mat = Matrix.hstack(*(Matrix.vstack(*(b.vec() for b in u)) for u in rows))
    return [rows[i] for i in mat.to_DM(domain=QQ_I).rref()[1]]


def close(seed, operations):
    b = basis(seed)
    while True:
        c = basis(b+[f(x) for x in b for f in operations])
        if len(c) == len(b):
            return b
        b = c


def algebra(tables):
    left, right = tables
    assert left.keys() == right.keys()
    h = tuple(map(mean, tables))
    assert all(a.trace() == 1 for a in h)
    ranks, units, plus = zip(*(support(a) for a in h))
    z = [times((left[k], right[k]), plus) for k in left]
    gen = close(z, [lambda x: times(times(h, x), plus)])
    alg = close([units], [lambda x, g=g: times(x, g) for g in gen])
    d, e = ranks
    assert len(alg) <= d*d+e*e
    assert len(basis(alg+[times(times(plus, v), h) for v in alg])) == len(alg)
    return h, alg, ranks


def first(tables):
    """First normalized disagreement, first clean disagreement, algebra size."""
    h, alg, (d, e) = algebra(tables)
    finite = clean_output = None
    rho, sigma = h
    for k in range(1, max(d*e, d+e)+1):
        a, b = rho.trace(), sigma.trace()
        for x, y in alg:
            u, v = (rho*x).trace().expand(), (sigma*y).trace().expand()
            if k <= d*e and u*b != v*a and finite is None:
                finite = k
            if k <= d+e and u != v and clean_output is None:
                clean_output = k
        rho, sigma = times((rho, sigma), h)
    return finite, clean_output, len(alg)


def check(tables, expected):
    n, c, size = first(tables)
    tests = (c is None, n is None, n != 1)
    if expected is not None:
        assert tests == expected, (tests, expected, n, c)
    direct = tuple(original.decide(tables, key)[0]
                   for key in ('unitary', 'finite', 'limit'))
    assert tests == direct
    return n, c, size


def triangle(sign):
    v = eye(4)
    a = [v[:, 0]+2*v[:, 2], v[:, 1]+2*v[:, 0], v[:, 2]+2*sign*v[:, 1]]
    g = Matrix.hstack(*a)
    # Keep a dense singular support, using an orthogonal reflection.
    u = Matrix([1, 2, 3, I])
    t = eye(4) - 2*u*u.H/(u.H*u)[0]
    states = [clean(t*x*eye(3)[j, :]) for j, x in enumerate(a)]
    return g.H*g, blocks(states)


def signs():
    (g, a), (f, b) = triangle(1), triangle(-1)
    env = Matrix(3, 3, lambda i, j: g[i, j]/f[i, j])
    assert f.multiply_elementwise(env) == g and env.det() == -4
    assert g.multiply_elementwise(env) == f
    assert original.decide((a, b), 'bare')[0]
    observed = []
    for t in (a, b):
        r = mean(t)
        rank, _, ri = support(r)
        assert rank == 3 and r.rows == 4
        x, y, z = (t[i, i] for i in range(3))
        assert x*y != y*x
        assert (x*y*z).trace() == Q(8 if t is a else -8, 15**3)
        observed.append(clean(r**2*x*ri**2*y*ri).trace())
    assert observed == [Q(-16, 135), Q(-32, 105)]
    print("triangle", observed, check((a, b), (False,)*3))


def erasure(s):
    # Columns 0,1 carry R=0, columns 2,3 carry R=1.
    f = eye(4)
    p = [f[:, 0]*f[0, :]+s*f[:, 1]*f[1, :],
         s*f[:, 1]*f[2, :]+f[:, 2]*f[3, :]]
    return blocks(p), blocks([z.T for z in p])


def directions():
    (a, b), (c, d) = erasure(1), erasure(3)
    # Explicit stochastic channel on Alice, column convention.
    kernel = Matrix([[Q(1, 5), 0, 0, 0], [Q(4, 5), 1, Q(4, 5), 0],
                     [0, 0, Q(1, 5), 0], [0, 0, 0, 1]])
    for k in a:
        assert diag(*(kernel*a[k].diagonal().T)) == c[k]
    assert all(sum(kernel[:, j]) == 1 for j in range(4))
    # Trace norm of the Hermitian off-diagonal combination of Bob blocks.
    norms = []
    for t in (b, d):
        z = t[0, 1]+t[1, 0]
        norms.append(sum(abs(k)*v for k, v in z.eigenvals().items()))
    assert norms == [Q(1, 2), Q(9, 10)]
    for k in a:
        # Same letters even after all modular shifts, same ordinary traces.
        x, y = a[k]*support(mean(a))[2], c[k]*support(mean(c))[2]
        assert x == y and x.is_diagonal()
    vals = [(mean(t)*(t[0, 0]*support(mean(t))[2])**2).trace() for t in (a, c)]
    assert vals == [Q(3, 8), Q(11, 40)]
    print("one direction", norms, vals, check((a, c), (False,)*3))
    # Tensor an Alice-reference Bell pair. This gives a noncommuting algebra.
    ab = blocks([eye(2)[:, 0], eye(2)[:, 1]])
    def with_bell(t):
        return {(2*i+k, 2*j+l): kronecker_product(m, n)
                for (i, j), m in t.items() for (k, l), n in ab.items()}
    assert first((with_bell(a), with_bell(c))) == (1, 1, 12)


def flagged(z, extra):
    # Two orthogonal flags. The second contains a specified Schmidt law.
    d = 1+len(z)+extra
    return blocks([diag(1, *([0]*(d-1))), diag(0, *z, *([0]*extra))])


def costs():
    for k, u, v in ((3, (0, 7, 7), (3, 5, 8)),
                    (4, (0, 2, 8, 9, 9, 13), (1, 5, 6, 7, 12, 12))):
        for j in range(1, k+1):
            assert (sum(x**(2*j) for x in u) == sum(x**(2*j) for x in v)) == (j < k)
        a, b = flagged(u, 0), flagged(v, 1)
        result = check((a, b), (False, False, True))
        assert result == (k, k, 2)
        print("first power", result, "ambient", mean(a).rows, mean(b).rows)
    # Change a common independent bipartite factor, then require its return.
    base = blocks([Matrix([[1, I], [0, 1]]), Matrix([[0, 1], [0, 0]])])
    def lifted(p):
        return {k: kronecker_product(x, diag(*p)) for k, x in base.items()}
    a = lifted([1, 0])
    b = lifted([Q(1, 5), Q(4, 5), 0])
    print("discard allowed", check((a, b), (False, True, True)))
    # Same unequal ranks on each side, simultaneously rotated.
    u = eye(3)
    w = Matrix([1, 2*I, 3])
    h = u-2*w*w.H/(w.H*w)[0]
    rot = kronecker_product(eye(2), h)
    print("clean", check((b, {k: clean(rot*m*rot.H) for k, m in b.items()}),
                         (True, True, True)))


if __name__ == '__main__':
    signs()
    directions()
    costs()
