"""Interior native sign recovery and its distinct-scope six-site control."""

from fractions import Fraction
from itertools import product
from math import copysign, sqrt
from random import Random


# First entry has the negative literal. The six minority counts are exactly two.
TEMPLATE = [(4, 0, 5), (4, 2, 3), (0, 1, 5), (0, 2, 3), (3, 0, 1), (3, 0, 5),
            (2, 0, 4), (2, 0, 1), (1, 2, 5), (1, 2, 3), (5, 1, 3), (5, 2, 3)]


def signed_rows():
    return [((u, -1), (v, 1), (w, 1)) for u, v, w in TEMPLATE]


def adjacency(rows, n):
    matrix = [[0]*n for _ in range(n)]
    for row in rows:
        for i in range(3):
            for j in range(i):
                a, s = row[i]
                b, t = row[j]
                matrix[a][b] += s*t
                matrix[b][a] += s*t
    return matrix


def loss(rows, word):
    return sum(len({word[i]*s for i, s in row}) == 1 for row in rows)


def elimination_pivots(matrix, shift):
    n = len(matrix)
    work = [[Fraction(matrix[i][j] + shift*(i == j)) for j in range(n)] for i in range(n)]
    pivots = []
    for k in range(n):
        pivot = work[k][k]
        assert pivot
        pivots.append(pivot)
        for i in range(k+1, n):
            for j in range(k+1, n):
                work[i][j] -= work[i][k]*work[k][j]/pivot
    return pivots


def relaxed_value(rows, vectors):
    score = 0
    for row in rows:
        score += 1
        for i in range(3):
            for j in range(i):
                a, s = row[i]
                b, t = row[j]
                score += s*t*sum(x*y for x, y in zip(vectors[a], vectors[b]))
    return score/4


def template_controls():
    rows = signed_rows()
    A = adjacency(rows, 6)
    assert len({frozenset(r) for r in TEMPLATE}) == 12
    assert [sum(i in r for r in TEMPLATE) for i in range(6)] == [7, 6, 7, 7, 3, 6]
    assert [sum(row) for row in A] == [-4]*6
    passing = [w for w in product((-1, 1), repeat=6) if loss(rows, w) == 0]
    assert set(passing) == {(-1,)*6, (1,)*6}
    assert sum(x < 0 for x in elimination_pivots(A, 3)) == 2
    assert sum(x < 0 for x in elimination_pivots(A, 5)) == 1
    degrees = {p: sum(set(p) <= set(r) for r in TEMPLATE)
               for p in ((a, b) for a in range(6) for b in range(a+1,6))}
    assert [p for p,d in degrees.items() if d == 0] == [(1,4)]
    tangent = [0, 0, -1, 1, 0, 1]
    assert sum(tangent[i]*tangent[j]*A[i][j] for i in range(6) for j in range(6)) + 4*sum(x*x for x in tangent) == -2
    vectors = []
    for u in tangent:
        z = Fraction(u, 10)
        vectors.append(((1-z*z)/(1+z*z), 2*z/(1+z*z)))
    assert all(sum(t*t for t in v) == 1 for v in vectors)
    value = relaxed_value(rows, vectors)
    assert value < 0
    return value


def jacobi_eigenpair(A, target):
    """Small independent real symmetric eigensolver for the finite control."""
    n = len(A)
    work = [list(map(float, row)) for row in A]
    vectors = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(60*n*n):
        p, q = max(((i, j) for i in range(n) for j in range(i+1, n)), key=lambda pair: abs(work[pair[0]][pair[1]]))
        if abs(work[p][q]) < 1e-10:
            break
        tau = (work[q][q]-work[p][p])/(2*work[p][q])
        t = copysign(1, tau)/(abs(tau)+sqrt(1+tau*tau))
        c = 1/sqrt(1+t*t)
        s = t*c
        v = work[p][q]
        work[p][p] -= t*v
        work[q][q] += t*v
        work[p][q] = work[q][p] = 0
        for i in range(n):
            if i not in (p,q):
                a,b = work[i][p],work[i][q]
                work[p][i] = work[i][p] = c*a-s*b
                work[q][i] = work[i][q] = s*a+c*b
            a,b = vectors[i][p],vectors[i][q]
            vectors[i][p],vectors[i][q] = c*a-s*b,s*a+c*b
    mode = min(range(n), key=lambda j: abs(work[j][j]-target))
    assert min(work[i][i] for i in range(n)) < work[mode][mode]-1
    return work[mode][mode], [vectors[i][mode] for i in range(n)]


def update(A, word):
    fields = [sum(a*b for a,b in zip(row,word)) for row in A]
    return [(-1 if f > 0 else 1) if f else old for f,old in zip(fields,word)]


def lift_control():
    K = 3
    n = 6*K
    rng = Random(21850)
    names = list(range(n))
    rng.shuffle(names)
    h = [rng.choice([-1,1]) for _ in names]
    rows = []
    # A small complete-product lift has exactly zero pair discrepancy.
    deleted_sites = set()
    for a,b,c in TEMPLATE:
        for sheets in product(range(K), repeat=3):
            sites = [names[K*i+s] for i,s in zip((a,b,c), sheets)]
            if not set(sites) & deleted_sites and rng.randrange(12) == 0:
                deleted_sites.update(sites)
                continue
            gauge = rng.choice((-1,1))
            rows.append(tuple((i, s*gauge*h[i]) for i,s in zip(sites,(-1,1,1))))
    assert deleted_sites and loss(rows, h) == 0
    A = adjacency(rows, n)
    eigenvalue, eigenvector = jacobi_eigenpair(A, -4*K*K)
    assert abs(eigenvalue+4*K*K) < 4
    anchor = max(range(n), key=lambda i: abs(eigenvector[i]))
    predicted = [1 if eigenvector[i]*eigenvector[anchor] > 0 else -1 for i in range(n)]
    assert loss(rows, predicted) == 0 and all(x*y == predicted[0]*h[0] for x,y in zip(predicted,h))
    for i in range(n):
        damaged = predicted[:]
        damaged[i] *= -1
        assert update(A, damaged) == predicted
    return n, len(rows), eigenvalue


if __name__ == '__main__':
    print('six-site fractional Gram loss', template_controls())
    n, m, eigenvalue = lift_control()
    print(f'permuted, switched {n}-site control has {m} clauses; recovered interior eigenvalue {eigenvalue:.6f}')
    print(f'full word recovered; all {n} single-site corruptions corrected in one simultaneous update')
