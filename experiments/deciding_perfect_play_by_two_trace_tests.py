"""Exact tests on two explicit states with a shared purifying reference.

Run with Python 3 and SymPy 1.14. Sparse examples keep the code readable.
The span routines retain actual words, with auxiliary rows only for rank.
"""

from sympy import (I, QQ_I, Matrix, Poly, Rational, SparseMatrix,
                   diag, eye, factor_list, kronecker_product, zeros)
from sympy.polys.polytools import gcdex


def block(n, i, j, val=1):
    return SparseMatrix(n, n, {(i, j): val})


def matrixsum(mats):
    mats = list(mats)
    return sum(mats[1:], mats[0])


def gram(slices):
    return {(i, j): compact(x*y.H) for i, x in enumerate(slices)
            for j, y in enumerate(slices)}


def density(table):
    return matrixsum(v for (i, j), v in table.items() if i == j)


def tensor(a, b):
    return SparseMatrix(kronecker_product(SparseMatrix(a), SparseMatrix(b)))


def compact(a):
    return SparseMatrix(a.applyfunc(lambda x: x.expand(complex=True)))


def gaussian(pair):
    return tuple(a.expand().to_DM(domain=QQ_I).to_sparse() for a in pair)


def independent(rows, pair):
    row = {(h, i, j): x for h, a in enumerate(pair)
           for (i, j), x in a.to_dok().items()}
    while row:
        pivot = min(row)
        c = row[pivot]
        if pivot not in rows:
            rows[pivot] = {j: x/c for j, x in row.items()}
            return True
        for j, x in rows[pivot].items():
            y = row.get(j, QQ_I.zero)-c*x
            if y:
                row[j] = y
            else:
                row.pop(j, None)
    return False


def support(r):
    # Rational orthogonal projector and Moore-Penrose inverse.
    d = Matrix.hstack(*r.columnspace())
    p = compact(d*(d.H*d).inv()*d.H)
    return p, compact((r + eye(r.rows)-p).inv()*p)


def mul(a, b):
    return tuple(compact(x*y) for x, y in zip(a, b))


def independent_generators(tables, mode):
    a, b = tables
    r, s = map(density, tables)
    assert a.keys() == b.keys() and r.trace() == s.trace() > 0
    if mode in ('limit', 'bare'):
        (p, ri), (q, si) = map(support, (r, s))
        test, start = (r, s), (p, q)
        seeds = [((k, 0), mul((a[k], b[k]), (ri, si))) for k in a]
    elif mode in ('finite', 'unitary'):
        if mode == 'finite':
            # Swap the two marginal factors before testing for unitary similarity.
            seeds = [((k, 0), (tensor(a[k], s), tensor(b[k], r))) for k in a]
            n = r.rows*s.rows
        else:
            n = max(r.rows, s.rows)
            seeds = [((k, 0), (diag(a[k], zeros(n-r.rows)),
                               diag(b[k], zeros(n-s.rows)))) for k in a]
        start = test = (eye(n), eye(n))
    else:
        raise ValueError(mode)
    generators, base = [], {}
    for tag, pair in seeds:   # the list is a queue of actual iterates
        if independent(base, gaussian(pair)):
            generators.append((tag, pair))
            if mode == 'limit':
                k, h = tag
                seeds.append(((k, h+1), mul(mul(test, pair), (ri, si))))
    return start, generators, test


def decide(tables, mode):
    """Return (decision, span rank so far, separating word, trace values)."""
    start, generators, weights = independent_generators(tables, mode)
    generators = [(tag, gaussian(pair)) for tag, pair in generators]
    weights = gaussian(weights)
    frontier, basis = [((), gaussian(start))], {}
    for word, pair in frontier:
        if not independent(basis, pair):
            continue
        values = tuple(QQ_I.to_sympy(sum((v for (i, j), v in (a*b).to_dok().items()
                                          if i == j), QQ_I.zero))
                       for a, b in zip(weights, pair))
        if values[0] != values[1]:
            return False, len(basis), word, values
        for tag, z in generators:
            frontier.append((word+(tag,), tuple(a*b for a, b in zip(pair, z))))
    return True, len(basis), (), ()


def check(name, p, q, expected, verbose=True):
    tables = gram(p), gram(q)
    modes = 'unitary', 'finite', 'limit'
    out = [decide(tables, m) for m in modes]
    actual = tuple(a[0] for a in out)
    assert actual == expected, (name, out, expected)
    if verbose:
        print(name, actual, [a[1] for a in out])
    return out


def signature(m):
    """Rational sign on a trace-norm-one Hermitian game matrix, else None."""
    m = compact(m)
    assert compact(m.H-m).nnz() == 0
    poly = m.charpoly()
    x = poly.gen
    f, g = Poly(1, x, domain='QQ'), Poly(1, x, domain='QQ')
    for poly0, _ in factor_list(Poly(poly.as_expr(), x, domain='QQ'))[1]:
        poly0 = poly0.monic()
        c = poly0.all_coeffs()
        if poly0.as_expr() == x or all((-1)**i*v > 0 for i, v in enumerate(c)):
            f *= poly0
        elif all(v > 0 for v in c):
            g *= poly0
        else:
            # Some Galois conjugate has the opposite sign.
            return None
    a, b, h = gcdex(f, g)
    assert h.as_expr() == 1
    s = zeros(m.rows)
    for c in (b*g-a*f).all_coeffs():
        s = compact(s*m + c*eye(m.rows))
    assert compact(s.H-s).nnz() == 0 and compact(s*s-eye(s.rows)).nnz() == 0
    return s if compact(s*m).trace().expand(complex=True) == 1 else None


def xor_tables(m, n):
    """n = Alice's dimension. Cancel the same reference weights on both sides."""
    s = signature(m)
    if s is None:
        return None
    r = compact(m*s)
    w, p = [], []
    while r.nnz():
        i = next(i for i in range(r.rows) if r[i, i].is_positive)
        v, d = r[:, i]/r[i, i], r[i, i]
        p.append(v)
        w.append(d)
        r = compact(r - d*v*v.H)
    q = [s*v for v in p]
    residues = matrixsum(d*v*u.H for d, v, u in zip(w, p, q)) - m
    assert compact(residues).nnz() == 0
    assert m.rows % n == 0
    # Use weight d_i on diagonal slots, and drop the common nonzero
    # reference scalar on each off-diagonal slot.
    def table(group):
        t = gram([v.reshape(n, m.rows//n) for v in group])
        return {k: compact(a*w[k[0]]) if k[0] == k[1] else a for k, a in t.items()}
    return table(p), table(q)


def run():
    half, i = Rational(1, 2), I
    unit, finite, limit, no = [(True, True, True), (False, True, True),
                                (False, False, True), (False, False, False)]
    e, f = block(5, 0, 0), block(5, 1, 1)
    bell = (eye(5)-e)*half
    check("one label, rank four required", [e], [bell], finite)
    check("conditioned exchange", [e, f], [e, bell], limit)
    p, q = [block(2, 0, 0), block(2, 1, 1)], [block(2, 0, 0),
           Matrix([[0, Rational(3, 5)], [0, Rational(4, 5)]])]
    tables = (gram(p), gram(q))
    assert decide(tables, 'bare')[0]
    out = check("nonorthogonal labels", p, q, no)
    print("separating conjugated word", out[-1][2:])
    for t, expected in zip(tables, (0, Rational(-9, 16))):
        r = density(t)
        z = [t[j, j]*r.inv() for j in range(2)]
        val = (r*r*z[0]*r.inv()*z[1]).trace()/r.trace()
        assert val == expected
    # Two sets of noncommuting reference blocks, with a common unitary
    # change, a dangling null direction, and a changing auxiliary pair.
    u = Matrix([[3, 4*i], [4*i, 3]])/5
    assert u.H*u == eye(2)
    w = Matrix([[1, 2*i], [1, 1]])
    for t in range(1, 4):
        x = [Matrix([[t, 1], [i, t]]), w]
        y = [compact(u*v*u.T) for v in x]
        check("local rotations", x, y, unit, False)
        check("noncommuting finite", x, [tensor(v, diag(3, 4)/5) for v in y],
              finite, False)
        check("null embedding", x, [diag(v, 0) for v in y], unit, False)
    print("complex rotations, finite resources and null embeddings checked")
    # The two directions of a reference-controlled exchange are both present.
    x = [diag(v, zeros(2)) for v in [u, w]]
    y = [diag(zeros(2), v) for v in [u, w]]
    full = [tensor(v, diag(1, 0)) for v in x+y]
    cond = [tensor(v, diag(1, 0)) for v in x] + [tensor(v, diag(3, 4)/5) for v in y]
    check("noncommuting conditioned exchange", full, cond, limit)
    ket, ent = (v.reshape(25, 1) for v in (e, bell))
    swap = (ket*ent.H + ent*ket.H)*half
    r = Matrix([[1, i], [-i, -1]])/4
    assert signature(r) is None
    z = Matrix([[2, i], [-i, 3]])/5
    assert signature(z) == eye(2) and signature(z/2) is None
    z0 = diag(1, -1)/2
    for tag, m, n, expected in (
            ("classical", z0, 2, (True, True)),
            ("exchange", swap, 5, (False, True)),
            ("one local party", z0, 1, (True, True)),
            ("frustrated diagonal", diag(1,1,1,-1)/4, 2, (False, False))):
        h = xor_tables(m, n)
        actual = tuple(decide(h, mode)[0] for mode in ("unitary", "limit"))
        assert actual == expected
        print("XOR", tag, actual)
    # Independent oracle on 2 x 3 classical XOR. Every nonzero entry must
    # factor into two local signs, including for an entangled perfect play.
    wins = 0
    for mask in range(64):
        signs = [1-2*((mask >> bit) & 1) for bit in range(6)]
        ok = len({x*y for x, y in zip(signs[:3], signs[3:])}) == 1
        h = xor_tables(diag(*signs)/6, 2)
        assert all(decide(h, mode)[0] == ok for mode in ("unitary", "limit"))
        wins += ok
    assert wins == 16
    print("2 x 3 complete sign tables", wins, "of 64")
    # Two algebraic conjugates of the same sign, with a nontrivial complex
    # sign projection. The rational CRT and LDL steps must both work.
    basis = diag(1, u, 1)
    test = compact(basis*diag(z, -z)*basis.H/2)
    assert signature(test) == compact(basis*diag(1, 1, -1, -1)*basis.H)
    h = xor_tables(test, 2)
    assert not decide(h, "limit")[0]
    # The complex off-diagonal forces simplification of the rational
    # elimination residue. Structural equality alone can reject zero.
    a = Matrix([[4, 1+I], [1-I, 2]])
    m = diag(a, a, -a, -a)/24
    assert signature(m) == diag(eye(4), -eye(4))
    h = xor_tables(m, 2)
    assert all(decide(h, mode)[0] for mode in ("unitary", "finite", "limit"))
    # A rational complex rotation also mixes the two signs themselves.
    big = tensor(u, eye(4))
    h = xor_tables(big*m*big.H, 2)
    assert all(decide(h, mode)[0] for mode in ("unitary", "finite", "limit"))
    # In a complex reflection both the involution and its norm test
    # contain products whose unsimplified expressions differ from one.
    for zval in (1+I, 3-2*I, 1-I, I, 4+7*I):
        x = Matrix([1, zval])
        reflection = compact(eye(2)-2*x*x.H/(x.H*x)[0].expand(complex=True))
        m = tensor(reflection/2, eye(2)/2)
        assert signature(m) == compact(tensor(reflection, eye(2)))
        h = xor_tables(m, 2)
        assert all(decide(h, mode)[0] for mode in ("unitary", "finite", "limit"))
        assert signature(m/2) is None
    print("two rank-eight purifications and five complex reflections passed")
    print("all exact checks passed")


if __name__ == '__main__':
    run()
