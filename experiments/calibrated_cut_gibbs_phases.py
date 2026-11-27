"""Exact moment and plateau controls for a padded ambient maximum-entropy fit."""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def block(r,n):
    levels=[comb(n,j)*r**(j*(n-j)) for j in range(n+1)]
    z=sum(levels)
    q=sum(t*j*(n-j) for j,t in enumerate(levels))/(z*comb(n,2))
    middle=sum(t for j,t in enumerate(levels) if n<=3*j<=2*n)/z
    return q,middle


def controls():
    checks=0
    for n in range(3,11):
        edges=list(combinations(range(n),2))
        for r in (Fraction(1,3),Fraction(2,5),Fraction(3,4)):
            q,middle=block(r,n)
            direct=[r**(w.bit_count()*(n-w.bit_count())) for w in range(1<<n)]
            total=sum(direct)
            probs=dict()
            for i,j in edges:
                err=sum(t for w,t in enumerate(direct) if ((w>>i)^(w>>j))&1)/total
                assert err==q
                checks+=1
                if i==0 and j==1:
                    for a,b in product(range(2),repeat=2):
                        probs[a,b]=sum(t for w,t in enumerate(direct)
                                       if (w&1,(w>>1)&1)==(a,b))/total
            assert probs[0,1]==probs[1,0]==q/2
            assert probs[0,0]==probs[1,1]==(1-q)/2
            assert r**(n-1)/(1+r**(n-1))<=q
            assert (2*middle)**9<=2**(9*n)*(q/(1-q))**(2*n)
            # Directly test the conditional relative-to-uniform interpolation
            # constant used by the Fisher proof, with the actual fitted coupling.
            for rest in range(1<<(n-2)):
                four=[direct[(rest<<2)+j] for j in range(4)]
                assert 4*min(four)>=r**(2*(n-1))*sum(four)
                checks+=1
    return checks


def transitions():
    tested=0
    n=10
    tails=[j for j in range(n+1) if 3*j<n or 3*j>2*n]
    for a,b,c,d in product(tails,repeat=4):
        differs=lambda x,y:(2*x>n)!=(2*y>n)
        if differs(a,b)==differs(c,d):
            continue
        # Each block takes at least its endpoint cardinality gap many changes.
        # A cut may also choose a common complement for its ending representative.
        assert 3*min(max(abs(a-c),abs(b-d)),
                     max(abs(a-(n-c)),abs(b-(n-d))))>=n
        tested+=1
    return tested


def centered_cross():
    n=3
    states=list(product((-1,1),repeat=5))
    # Old two-spin law intentionally biased and correlated.
    old=lambda a,b:Fraction({(-1,-1):1,(-1,1):2,(1,-1):3,(1,1):4}[a,b],10)
    xwt=lambda t:Fraction(1,2)**(t*(n-t))
    z=sum(comb(n,t)*xwt(t) for t in range(n+1))
    wt=[old(*w[:2])*xwt(sum(j==1 for j in w[2:]))/z for w in states]
    def expect(values):
        return sum(p*a for p,a in zip(wt,values))
    def cov(f,g):
        return expect([a*b for a,b in zip(f,g)])-expect(f)*expect(g)
    singles=[[w[i] for w in states] for i in range(5)]
    old_mean=[expect(v) for v in singles[:2]]
    mixed={(i,j):[(w[i]-old_mean[i])*w[j] for w in states]
           for i,j in product(range(2),range(2,5))}
    checked=0
    for (i,j),f in mixed.items():
        for (l,k),g in mixed.items():
            assert cov(f,g)==cov(singles[i],singles[l])*cov(singles[j],singles[k])
            checked+=1
        for g in singles:
            assert cov(f,g)==0
            checked+=1
    return checked


if __name__=='__main__':
    print('Replica probabilities, conditional atoms and energy checks:',controls())
    print('Separated quotient count transitions:',transitions())
    print('Centered covariance tensor and orthogonality checks:',centered_cross())
