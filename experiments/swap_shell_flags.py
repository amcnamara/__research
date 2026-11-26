"""Exact small opposite-flag decompositions of binary SWAP and their physical ranks."""
from fractions import Fraction
from itertools import product
from math import comb, log2


def echelon(rows, n):
    a = [list(map(Fraction,row)) for row in rows]
    pivots = []
    for col in range(n):
        pivot = next((i for i in range(len(pivots),len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        i = len(pivots)
        a[i], a[pivot] = a[pivot], a[i]
        scale = a[i][col]
        a[i] = [v/scale for v in a[i]]
        for j in range(len(a)):
            if j != i and a[j][col]:
                c = a[j][col]
                a[j] = [x-c*y for x,y in zip(a[j],a[i])]
        pivots.append(col)
    return a,pivots


def linear_combination(columns, coord):
    return [sum(x*a[idx] for x,a in zip(coord,columns)) for idx in range(len(columns[0]))]


def multiply_linear(polynomial, slope):
    out = [0]*(len(polynomial)+1)
    for i,v in enumerate(polynomial):
        out[i] += v
        out[i+1] += slope*v
    return out


def col_basis(m):
    columns = []
    for j in range(m+1):
        coeff = [1]
        for h in range(m):
            coeff = multiply_linear(coeff, -3 if h < j else 1)
        columns.append(coeff)
    return columns


def line_for(m, row_indices, col_indices, columns):
    dim = len(col_indices)
    missing = sorted(set(range(m+1))-set(row_indices))
    cons = [[columns[j][k] for j in col_indices] for k in missing]
    a,pivots = echelon(cons, dim)
    free, = set(range(dim))-set(pivots)
    values = [Fraction(0)]*dim
    values[free] = Fraction(1)
    for i,j in enumerate(pivots):
        values[j] = -a[i][free]
    whole_col = [Fraction(0)]*(m+1)
    for j,v in zip(col_indices, values):
        whole_col[j] = v
    return linear_combination(columns,whole_col), whole_col


def physical_ranks(row_poly,m):
    # Word product R0 or R1 on a fixed subset. Symmetric tensor shell normalized by binomial.
    scale = 2**m
    word = range(1 << m)
    size = scale**2
    row = [[Fraction(0)]*size for _ in range(size)]
    col = [[Fraction(0)]*size for _ in range(size)]
    for x,y,u,v in product(word,repeat=4):
        # (I+S)/2 on plus positions and (I-S)/2 on minus positions
        shell = [1]
        for k in range(m):
            i,j,s,t = ((z>>k)&1 for z in (x,y,u,v))
            identity = int(i == s and j == t)
            swap = int(i == t and j == s)
            shell = [v0*(identity+swap) + v1*(identity-swap)
                     for v0,v1 in zip(shell+[0],[0]+shell)]
        term = sum(a*b/comb(m,k) for k,(a,b) in enumerate(zip(row_poly,shell)))/scale
        row[x*scale+y][u*scale+v] = term
        col[x*scale+u][y*scale+v] = term
    return len(echelon(row,size)[1]), len(echelon(col,size)[1])


def verify(m):
    rv = [comb(m,k)*3**(m-k) for k in range(m+1)]
    cv = list(reversed(rv))
    # Ties peeled from an endpoint, so the remaining set is an interval.
    ri = sorted(range(m+1),key=lambda k:(rv[k],k))
    ci = sorted(range(m+1),key=lambda k:(cv[k],k))
    cols = col_basis(m)
    vecs = []
    biggest = 0
    for i in range(m+1):
        r,c = line_for(m,ri[:i+1],ci[:m+1-i],cols)
        assert r[ri[i]] and c[ci[m-i]]
        rr = sum(v for a,v in zip(r,rv) if a)
        rc = sum(v for a,v in zip(c,cv) if a)
        assert rr >= rv[ri[i]] and rc >= cv[ci[m-i]]
        if m <= 3:
            assert physical_ranks(r,m) == (rr,rc)
        biggest = max(biggest,rr*rc)
        vecs.append(r)
    target = [(-1)**k*comb(m,k) for k in range(m+1)]
    augmented = [list(v)+[entry] for v,entry in zip(zip(*vecs),target)]
    sol,pivots = echelon(augmented,m+1)
    coefficients = [r[-1] for r in sol]
    assert len(pivots) == m+1 and all(coefficients)
    assert linear_combination(vecs,coefficients) == target
    lower = max(v*w for v,w in zip(sorted(rv),sorted(cv,reverse=True)))
    assert lower <= biggest <= (m+1)**2*lower
    return biggest


def check():
    sizes = [verify(m) for m in range(1,15)]
    print('exact two-flag bases and full physical ranks through three lanes', sizes[:4],len(sizes))
    for m in [100,500,1200]:
        rv = sorted(comb(m,k)*3**k for k in range(m+1))
        prod_bound = max(x*y for x,y in zip(rv,reversed(rv)))
        print('sorted shell exponent bounds',m,round(log2(prod_bound)/m,5),
              round((log2(prod_bound)+2*log2(m+1))/m,5))


if __name__ == '__main__':
    check()
