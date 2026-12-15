"""Integer identities for a pair test on both socket tables, using only their orders."""
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form
from math import gcd
from random import Random
from itertools import combinations_with_replacement
from testing_unique_matching_extensions_at_girth_eight_and_ten import SOCKETS

def split(Z):
    """Integer basis split, verified in Z for reduction in every characteristic."""
    m, n = Z.shape
    H = hermite_normal_form(eye(n).col_join(Z))
    T = H[:n,:]
    assert T.det(method="domain-ge") in (-1,1)
    assert Z*T[:,:n-m] == Matrix.zeros(m,n-m)
    assert Z*T[:,n-m:] == eye(m)
    return T[:,:n-m]


def check(S):
    d = len(S[0])//2
    n = 2*d+6
    edges = [[(x-d,y-d) for x,y in zip(row[::2],row[1::2])] for row in S]
    for c,row in enumerate(edges):
        assert sorted(z for e in row for z in e) == [i for i in range(n) if i//6!=c]
    original = []
    for first,*rest in zip(*edges):
        for other in rest:
            original.append([first.count(i)-other.count(i) for i in range(n)])
    U = split(Matrix(original))
    assert U.shape==(n,6)

    # No division by two when collecting off-diagonal coefficients.
    def tensor(x,y):
        return [U[x,i]*U[y,j]+(U[x,j]*U[y,i] if i!=j else 0)
                for i,j in combinations_with_replacement(range(6),2)]
    together = Matrix([tensor(x,y) for e in edges for x,y in e])
    assert hermite_normal_form(together.T) == eye(21)
    # Independent certificate by computing just a few maximal minors.
    rng = Random(116)
    common = 0
    for attempts in range(1,401):
        minor = together[rng.sample(range(3*d),21),:]
        common = gcd(common, int(minor.det(method="domain-ge")))
        if common==1:
            break
    assert common==1

    # Impose each of the 18 Heawood rows on the 6 free C coefficients and
    # 7 left and 6 right sites. Check the affine directions over Q.
    aug = Matrix([[U[6*c+b-1,i] for i in range(6)] +
                  [int(k==(b-t)%7 or k==b+6) for k in range(13)]
                  for c,t in enumerate((0,1,3)) for b in range(1,7)])
    assert aug.rank()==17
    for t in (0,1,3):
        pin = Matrix([[int(j==6+(-t)%7) for j in range(19)]])
        assert aug.col_join(pin).rank()==18
    print("D,C",d,n,"split",len(original),6,"minor gcd",common,"trials",attempts,
          "free dimensions",2,1)


if __name__=='__main__':
    for g,S in SOCKETS.items():
        check(S)
