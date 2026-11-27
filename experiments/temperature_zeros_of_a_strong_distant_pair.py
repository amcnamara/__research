"""Exact sector coefficients and signed-zero reconstruction on paths and branched graphs."""

from fractions import Fraction
from itertools import product
from math import atanh, comb, log, pi
from cmath import exp


def polynomials(n, edges, u, v):
    m=len(edges)
    pol=[[0]*(m+1) for _ in range(2)]
    for s in product((-1,1),repeat=n):
        coeff=pol[s[u]!=s[v]]
        for k in range(m+1):
            # Expand (1+z)^a (1-z)^(m-a).
            a=sum(s[i]!=s[j] for i,j in edges)
            coeff[k]+=sum((-1)**(k-j)*comb(a,j)*comb(m-a,k-j)
                          for j in range(max(0,k-m+a),min(k,a)+1))
    return [[Fraction(x,1<<(n-1)) for x in row] for row in pol]


def path_roots(length, theta, cutoff, d):
    # P_+ = 1+(-z)^length; P_- = 1-(-z)^length.
    zplus=[-exp(1j*pi*(2*j+1)/length) for j in range(length)]
    zminus=[-exp(2j*pi*j/length) for j in range(length)]
    score=0
    for z,m in [(z,1) for z in zplus]+[(z,-1) for z in zminus]:
        if abs(z)<=cutoff:
            score+=m*(log(abs(1-theta/z))+sum((theta/z)**j/j for j in range(1,d+1)).real)
    answer=2*atanh((-theta)**length)
    err=2*length*(theta/cutoff)**(d+1)/((d+1)*(1-theta/cutoff))
    assert abs(answer-score)<=err+1e-12
    if cutoff>1:
        assert abs(answer-score)<1e-12


def main():
    cases=0
    for length in range(1,8):
        edges=[(i,i+1) for i in range(length)]
        plus,minus=polynomials(length+1,edges,0,length)
        assert plus[:length]==minus[:length] and plus[-1]==(-1)**length and minus[-1]==-plus[-1]
        for d in range(length):
            for rad in (.8, 1.2):
                path_roots(length,1/3,rad,d)
                cases+=1
    plus,minus=polynomials(7,[(0,1),(1,2),(2,3),(3,4),(4,5),(3,6),(4,6)],0,5)
    assert plus[:5]==minus[:5] and plus[5]!=minus[5]
    print(f"{cases} signed-root remainder checks and eight exact low-order sector agreements.")


if __name__=='__main__':
    main()
