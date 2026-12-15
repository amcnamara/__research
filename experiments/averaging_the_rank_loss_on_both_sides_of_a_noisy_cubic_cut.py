"""Compare all field masks against the opposite secant and exact kernel count."""
from decimal import Decimal, localcontext
from math import log2, sqrt

import numpy as np


def mask_table(m):
    # Find a primitive binary polynomial afresh, allowing even m as well.
    size = 1 << m
    for poly in range(size+1,2*size,2):
        powers = [1]
        for _ in range(size-1):
            y = 2*powers[-1]
            powers.append(y^poly if y>=size else y)
        if powers[-1]==1 and len(set(powers))==size-1:
            break
    else:
        raise AssertionError("missing field")
    cubed = np.zeros(size,dtype=int)
    for j,x in enumerate(powers[:-1]):
        cubed[x] = powers[3*j%(size-1)]
    signs = np.array([1-2*(x.bit_count()%2) for x in range(size)])
    return signs[np.arange(size)[:,None] & cubed[None,size//2:]]


def rank(n,j,s):
    # Extract binary cross differences. The affine and local phases cancel.
    basis = {}
    for i in range(j):
        row = 0
        u = 1<<i
        for k in range(j,n):
            v = 1<<k
            row = 2*row + int(s[u]*s[v]*s[u+v]*s[0]<0)
        while row:
            p = row.bit_length()-1
            if p not in basis:
                basis[p] = row
                break
            row ^= basis[p]
    return len(basis)


def entropy(S,t):
    z = np.vstack((np.ones(S.shape[1])*sqrt(1-t),S*sqrt(t/len(S))))
    if len(z)>z.shape[1]:
        z = z.T
    eig = np.linalg.eigvalsh(z@z.T/S.shape[1])
    eig = eig[eig>1.e-13]
    return -eig@np.log2(eig)


def w(r):
    return (1-2.**(-r))*log2(1+(1<<r))


def all_cuts(h):
    words = mask_table(h+1)
    loss = 0
    lower = 0.
    worst = 1.e9
    for j in range(1,h):
        ell = min(j,h-j)
        missing = 0
        for s in words:
            r = rank(h,j,s)
            m = 1<<r
            S = s.reshape(-1,1<<j).T
            T = S if len(S)<=S.shape[1] else S.T
            gram = T@T.T
            assert np.array_equal(m*gram@gram,(1<<h)*gram)
            for q in (1/16,2.**-24):
                x = sqrt(q*(1-q))
                slope = (entropy(S,.5+x)-entropy(S,.5-x))/(2*x)
                assert slope>=w(r)-1.e-9
                if r:
                    worst = min(worst,slope)
            missing += (1<<(ell-r))-1
            loss += ell-r
            lower += w(r)
        assert missing*(1<<(h-ell))==((1<<ell)-1)*len(words)
    lower /= len(words)
    maximum = h*h//4
    assert lower+1.e-10 >= max(maximum-17/3,w(1)*maximum/2)
    assert loss/len(words)<=5/3
    print(h,len(words)*(h-1),"loss",loss/len(words),
          "slope",round(lower,7),"least positive",round(float(worst),8))


def tiny():
    # h=2. Half the masks have rank one with P=I. The others give zero.
    with localcontext() as ctx:
        ctx.prec = 150
        q = Decimal(2)**-256
        t = (q*(1-q)).sqrt()
        a = Decimal(1)/2
        def H(x):
            return -(x*x.ln()+(1-x)*(1-x).ln())/Decimal(2).ln()
        slope = (H((a+t)/2)-H((a-t)/2))/(4*t)
        constant = Decimal(3).ln()/(4*Decimal(2).ln())
        assert 0 < slope-constant < q
        print("tiny",float(slope),float((slope-constant)/q))


if __name__ == "__main__":
    for height in range(2,10):
        all_cuts(height)
    tiny()
    h,q = 4097,2.**-20
    print("long",*(sqrt(q*(1-q))*(h*h//4-c) for c in (3*(h-1),17/3)))
