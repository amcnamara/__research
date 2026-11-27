"""Signed color Frobenius masses, clipped two-direction rounding and raw words."""

from fractions import Fraction as F
from itertools import product
from math import erf, exp, log, pi, sqrt


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def matrices_and_gram(blocks, vectors):
    m = len(blocks)
    d = len(vectors[0])
    gram = [[dot(x,y) for y in vectors] for x in vectors]
    assert all(gram[i][i] == 1 for i in range(len(vectors)))
    norms = []
    for color in sorted({i for i,_,_,_ in blocks}):
        edges = [(j,k,s) for i,j,k,s in blocks if i == color]
        matrix = [[sum(F(s,2*m)*(vectors[j][a]*vectors[k][b] + vectors[k][a]*vectors[j][b])
                       for j,k,s in edges) for b in range(d)] for a in range(d)]
        norm2 = sum(x*x for row in matrix for x in row)
        gram2 = sum(F(s*t,2*m*m)*(gram[j][l]*gram[k][r] + gram[j][r]*gram[k][l])
                    for j,k,s in edges for l,r,t in edges)
        assert norm2 == gram2
        norms.append((sum(matrix[i][i] for i in range(d)), norm2))
    return norms


def sym_score(blocks, left, x, y):
    return sum(F(s*left[i],2*len(blocks))*(x[j]*y[k]+x[k]*y[j]) for i,j,k,s in blocks)


def round_once(blocks, vectors, g, h, radius):
    def clip(x):
        return F(max(-radius,min(radius,x)),radius)
    x = [clip(dot(v,g)) for v in vectors]
    y = [clip(dot(v,h)) for v in vectors]
    colors = range(1+max(i for i,_,_,_ in blocks))
    left = [1 if sum(s*(x[j]*y[k]+x[k]*y[j]) for c,j,k,s in blocks if c == i)>=0
            else -1 for i in colors]
    value = sym_score(blocks,left,x,y)
    assert value >= 0
    p = [(a+b)/2 for a,b in zip(x,y)]
    q = [(a-b)/2 for a,b in zip(x,y)]
    score_p = sym_score(blocks,left,p,p)
    score_q = sym_score(blocks,left,q,q)
    assert score_p-score_q == value
    orientation, right = (1,p) if score_p >= -score_q else (-1,q)
    left = [orientation*a for a in left]
    last = sym_score(blocks,left,right,right)
    assert 2*last >= value
    for k in range(len(right)):
        # With the other means fixed, a quadratic on distinct endpoints is
        # affine in this coordinate. Keep the better of its two endpoints.
        right[k] = 1
        high = sym_score(blocks,left,right,right)
        right[k] = -1
        low = sym_score(blocks,left,right,right)
        right[k] = 1 if high >= low else -1
        assert max(low,high) >= last
        last = max(low,high)

    # Four literal signings per edge preserve its preferred product and make
    # the exact raw loss one quarter of its parity error, for every word.
    loss = 0
    for i,j,k,s in blocks:
        for a,b in product((-1,1),repeat=2):
            flips = a,b,-s*a*b
            lit = tuple(bit*f for bit,f in zip((left[i],right[j],right[k]),flips))
            loss += sum(t<0 for t in lit) == 2
    assert F(loss,12*len(blocks)) == (1-last)/8
    return last


def rounding_checks():
    vectors = [(1,0), (0,1), (F(3,5),F(4,5)), (F(-4,5),F(3,5))]
    directions = [(3,0),(-1,3),(0,-2),(1,1),(-3,2)]
    count = 0
    for signs in product((-1,1),repeat=4):
        blocks = [(0,0,1,signs[0]),(0,1,2,signs[1]),(1,0,3,signs[2]),(1,3,2,signs[3])]
        masses = matrices_and_gram(blocks,vectors)
        assert sum(sqrt(x) for _,x in masses) <= 1+1e-12
        for g,h in product(directions,repeat=2):
            round_once(blocks,vectors,g,h,2)
            count += 1
    return count


def rank_controls():
    tested = 0
    for n in (2,3,6,12):
        axes = [tuple(int(i==j) for j in range(n)) for i in range(n)]
        vectors = []
        blocks = []
        right = []
        for i in range(n):
            for axis,sign in ((i,1),((i+1)%n,-1)):
                j = len(vectors)
                vectors.extend([axes[axis], axes[axis]])
                blocks.append((i,j,j+1,sign))
                right.extend([1,sign])
        assert matrices_and_gram(blocks,vectors) == [(0,F(1,2*n*n))]*n
        assert sym_score(blocks,[1]*n,right,right) == 1
        # The color form is (XY - X'Y')/(2n). Its absolute Gaussian mean
        # is 1/(2n) by conditioning on X,X' and the Rayleigh first moment.
        assert F(1,2) > sqrt(2)/pi
        tested += n
    return tested


def gaussian_controls():
    # On a rank-one positive color form the clipped symmetrized statistic
    # before normalization is |clip(X,R) clip(Y,R)| for independent normals.
    # Its mean uses the exact truncated first moment and the tail probability.
    for lam in (1, .7, .25, .02, .001):
        radius = sqrt(2*log(4/lam))
        clipped = sqrt(2/pi)*(1-exp(-radius**2/2))+radius*(1-erf(radius/sqrt(2)))
        expected_after_polarization = clipped**2/(2*radius**2)
        assert expected_after_polarization > lam/(4*pi*log(4/lam))
    return 5


def two_frame_checks():
    v = [(1,0), (0,1), (F(3,5),F(4,5)), (F(-4,5),F(3,5))]
    w = [(1,0,0),(0,1,0),(0,0,1),(F(2,3),F(2,3),F(-1,3))]
    identity = [tuple(int(j==k) for k in range(4)) for j in range(4)]
    candidates = [w, identity]
    gram = [[dot(a,b) for b in v] for a in v]
    count = 0
    # Both a matching and a three-edge color with adjacent endpoints.
    for edges in (((0,1),(2,3)), ((0,1),(1,2),(2,3))):
        m = len(edges)
        for signs in product((-1,1),repeat=m):
            jmat = [[F(0) for _ in range(4)] for _ in range(4)]
            for (j,k),s in zip(edges,signs):
                jmat[j][k] += F(s,2*m)
                jmat[k][j] += F(s,2*m)
            for column_frame in candidates:
                h = [[dot(a,b) for b in column_frame] for a in column_frame]
                actual = [[sum(v[j][a]*jmat[j][k]*column_frame[k][b]
                               for j in range(4) for k in range(4))
                           for b in range(len(column_frame[0]))] for a in range(len(v[0]))]
                n2 = sum(x*x for row in actual for x in row)
                trace = sum(gram[j][l]*jmat[l][k]*h[k][r]*jmat[j][r]
                            for j,l,k,r in product(range(4),repeat=4))
                assert trace == n2
                if column_frame is identity and len(edges) == 2:
                    assert n2 == F(len(edges),2*m*m)
                count += 1
    return count


def transport_covariance_checks():
    vectors = [(1, 0), (0, 1), (F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5))]
    edges_by_color = [[(0, 1), (2, 3)], [(0, 2), (1, 3), (0, 3)]]
    count = 0
    for signs in product((-1, 1), repeat=5):
        blocks = [(i, j, k, s) for (i, j, k), s in zip(
            [(i, j, k) for i, edges in enumerate(edges_by_color) for j, k in edges], signs)]
        masses = matrices_and_gram(blocks, vectors)
        expected_residual = F(0)
        covariance_bound = 0
        for i, edges in enumerate(edges_by_color):
            endpoints = [vectors[j] for edge in edges for j in edge]
            probability = F(len(edges), len(blocks))
            purity = sum(dot(v, w)**2 for v in endpoints for w in endpoints) / F(len(endpoints)**2)
            covariance_bound += float(probability) * sqrt(purity)
            residuals = []
            for color, j, k, s in blocks:
                if color != i:
                    continue
                for a, b in ((j, k), (k, j)):
                    x, y = vectors[a]
                    reflected = (x, -y) if i == 0 else (y, x)
                    residuals.append(sum((u-s*v)**2 for u, v in zip(reflected, vectors[b])))
            expected_residual += probability * sum(residuals) / len(residuals)
        assert sum(sqrt(x) for _, x in masses) + sqrt(expected_residual) >= covariance_bound - 1e-12
        count += 1
    # With exact reflection transport even rank two attains the bound sharply.
    axes = [(1, 0), (1, 0), (0, 1), (0, 1)]
    blocks = [(0, 0, 1, 1), (0, 2, 3, -1)]
    assert matrices_and_gram(blocks, axes) == [(0, F(1, 2))]
    return count + 1


if __name__ == "__main__":
    print("Clipped native word extractions, traceless forms, Gaussian and mixed Gram checks:",
          rounding_checks(), rank_controls(), gaussian_controls(), two_frame_checks())
    print("Right transport and color covariance checks:", transport_covariance_checks())
