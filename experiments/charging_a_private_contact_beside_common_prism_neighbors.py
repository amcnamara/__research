"""One private unit alongside arbitrarily many contacts seeing both hubs.

As in the common-contact certificate, floats only choose witnesses.
Use Python with assertions enabled for the exact inequalities.
"""
from functools import lru_cache
from math import ceil
from sys import argv

import numpy as np

from bounding_contacts_repeated_below_independent_prism_twins import (
    S, F, scalar, exponents, terminal, largest, mul, parent, group, width,
)

DEPTH = 22
MANY = 10
GRID = 1<<96
FRESH, SPENT = F(16,17), F(8,9)


@lru_cache(None)
def mixed(common,private,r):
    """Bound Y B(1+3r)/(1+r B+2r BY) over the two interval lower powers."""
    size = len(common)+1
    assert len(private)==size-1
    t,_,_,ratio,indices = exponents(size)
    q = 3*r
    # Power applied to Y is (1+2*i/j)/3. Its input exponent can
    # lie strictly between consecutive grid points.
    theta = (1+2*ratio)/3
    peak = np.minimum(1,(1-ratio)/(ratio*float(q)))
    costs = ratio*np.log(np.array(common)/S)
    costs += (1-ratio)*np.log(np.maximum(peak,1.e-99))
    costs += np.log((1+float(q))/(1+float(q)*peak))
    costs += theta*np.interp(t[:,None]/theta,t,np.log(np.array(private)/S))
    costs[t[:,None]>t[None,:]] = np.inf

    n,b = q.numerator,q.denominator
    out = []
    for i,candidate in zip(indices,np.argmin(costs,axis=1),strict=True):
        j = int(candidate)+1
        assert i<=j<size
        d = j+2*i
        l,rem = divmod(3*i*j,d)
        assert 1<=l<=j and (not rem or l<j)
        e = n*i
        a = min(e,b*(j-i))
        k = max(S,ceil(S*np.exp(costs[i-1,j-1]))+2)
        # Raise to 3j. The input product uses 3i+d powers of S.
        left = (k*(b*e+n*a))**(3*j)*S**(5*i)
        right = common[j-1]**(3*i)*private[l-1]**(d-rem)
        if rem:
            right *= private[l]**rem
        right *= (n+b)**(3*j)*a**(3*(j-i))*e**(3*i)*S**(2*j)
        assert left>=right
        out.append(k)
    return tuple(out)


def premium(fresh):
    # Upper bound the sum of the three nonempty sectors if the private
    # contact is not itself a child. fresh is the extra available slot.
    return 1+2/(1+F(1,2**(4+fresh)))


def bounds(K,precision=None):
    assert 0<=K<=MANY
    many = K==MANY
    Q = precision or (96 if K in (1,2) else 48)
    one = (S,)*(Q-1)
    end = terminal(Q)
    half = scalar(F(3,2),Q)
    unit = largest([end,half])
    powers = lambda row,k: mul(one,*([row]*k))
    # At a given height, 'plain' permits the discount stop, and
    # ordinary[2], ordinary[3] are unit contacts with those slot caps.
    plain = solo = unit
    ordinary = {d:end for d in (2,3)}
    # solo_input[d] bounds the d-slot product before the parent step,
    # with the first hub removed but the second still present.
    solo_input = None

    def terms(m,p,i,j,b):
        # m fresh common on entering the node. p=1 if private fresh.
        # i fresh and j spent common in group, plus b private.
        q = FRESH**(K-i-j) if many else FRESH**(m-i)*SPENT**(K-m-j)
        C = mul(powers(ordinary[3],i),powers(ordinary[2],j))
        if not b:
            return group(C,q*premium(p)) if i+j else one
        if solo_input is None:
            # A and B are leaf vacancy products on this first step.
            return mixed(C,end,q) if i+j else group(end,2*q/(1+q))
        if not i+j:
            return parent(mul(solo_input[3+p],scalar(1+2*q/(1+q),Q)))
        return mixed(C,parent(solo_input[3+p]),q)

    init = range(1 if many else K+1)
    previous = {(m,p):[powers(unit,x) for x in range(6)]
                for m in init for p in range(2)}
    for dep in range(DEPTH):
        updated = {}
        for m,p in previous:
            choices = []
            for b in range(2):
                for i in range(min(5-b,K if many else m)+1):
                    later = (0 if many else m-i,p*(1-b))
                    values = []
                    for j in range(1 if many else min(5-i-b,K-m)+1):
                        values.append(mul(terms(m,p,i,j,b),previous[later][5-i-j-b]))
                    choices.append((later,largest((half,parent(largest(values))))))
            tab = [one]
            for s in range(1,6):
                tab.append(largest(mul(c,(tab if key==(m,p) else updated[key])[s-1])
                                   for key,c in choices))
            updated[m,p] = tab
        previous = updated
        # Leave one hub. Each unit that still touches it lost the other
        # incidence and has at most three regular slots after the parent.
        solo_input = {d:largest(mul(powers(solo,d-i),
                                   group(powers(ordinary[3],i),F(1)) if i else one)
                                for i in range(d+1)) for d in (3,4,5)}
        solo = largest((half,parent(solo_input[5])))
        ordinary = {d:parent(powers(plain,d)) for d in (2,3)}
        before,plain = plain,largest((half,parent(powers(plain,5))))

    def arm(a,b,c,v,w):
        # v,w indicate whether the private vertex sees this and the other end.
        m = K-a-b-c
        q = FRESH**(K-a-c) if many else FRESH**m*SPENT**b
        if not v and a+c==1:
            A = parent(mul(powers(before,3-c),scalar(1+q*premium(1-w),Q)))
        else:
            A = terms(m+a,1-w,a,c,v)
        return mul(A,previous[0 if many else m,(1-v)*(1-w)][5-a-c-v])

    rows = {}
    for v,w in ((0,0),(1,0),(1,1)):
        for c in range(6-v):
            for a in range(6-v-c):
                for b in range(6-w-c):
                    if a+b+c<=K:
                        rows[a,b,c,v,w] = width(arm(a,b,c,v,w),arm(b,a,c,w,v))
    return rows


if __name__=="__main__":
    highest = F(0)
    count = 0
    for k in map(int,argv[1:] or range(MANY+1)):
        data = bounds(k)
        top = max(data,key=data.get)
        count += len(data)
        highest = max(highest,data[top])
        print(k,len(data),top,data[top],float(data[top]),flush=True)
    if not argv[1:]:
        # At most two group tilts per path. Includes propagated errors.
        margin = F(512*(5**(DEPTH+2)-1),4*GRID)
        print("patterns,cap after rounding",count,float(highest+margin))
        assert highest+margin<F(49999,100000)
        assert (highest+margin)/2+F(1,1<<23)<F(1,4)
