"""Two private unit sites. Floating point only *proposes* powers.

The reported width checks use exact integers, via the one-contact
and independent-twin certificates. Run without -O. K=10 means >=10.
"""
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from sys import argv

from charging_a_private_contact_beside_common_prism_neighbors import (
    S, FRESH, SPENT, mixed, terminal, largest, scalar as make_scalar,
    mul, group, parent, width,
)

scalar = lru_cache(None)(make_scalar)

def pairbounds(K,Q=None,depth=28,*,two=None):
    assert 0<=K<=10 and depth>0
    if two is None:
        two = K==0 or K>=7
    if Q is None:
        Q = 48 if two else 96
    many=K==10
    one=(S,)*(Q-1)
    end=terminal(Q)
    half=scalar(F(3,2),Q)
    unit=largest([end,half])
    @lru_cache(None)
    def powers(row,k):
        assert k>=0
        return mul(one,*([row]*k))

    plain=solo=unit
    ordinary={d:end for d in (2,3,4)}
    solo_input=None

    def bonus(u):
        return F(2**(4+u),1+2**(4+u))
    def single(D,Y,b,s,empty):
        # In the empty common group use the exact single-site tilt.
        r=2*s/(1+s)
        if empty:
            if solo_input is None:
                return group(end,r)
            return parent(mul(solo_input[3+b],scalar(1+r,Q)))
        return mixed(D,Y,s)

    # i,j are common units, u,v the two private units, split
    # into full and reduced remaining incidence budgets.
    def terms(m,p,i,j,u,v):
        q=FRESH**(K-i-j) if many else FRESH**(m-i)*SPENT**(K-m-j)
        C=mul(powers(ordinary[3],i),powers(ordinary[2],j))
        if not u+v:
            return group(C,q*((1+bonus(int(p>0)))*(1+bonus(int(p>1)))-1)) if i+j else one
        b=int(u!=0)
        def Y(shift):
            return end if solo_input is None else parent(solo_input[3+shift])
        if u+v==1:
            return single(C,Y(b),b,q,i+j==0)
        # With both private, take a fresh one first when possible.
        # The common children still count in the first vacancy.
        first = FRESH**10 if many else q*SPENT**i*F(4,5)**j
        return mul(single(one,Y(b),b,first,True),single(C,Y(u-b),u-b,q,i+j==0))

    init=range(1 if many else K+1)
    previous={(m,p):[powers(unit,x) for x in range(6)] for m in init for p in range(2+two)}
    for _ in range(depth):
        updated={}
        for m,p in previous:
            choices=[]
            for u in range(p+1):
                for i in range(min(5-u,K if many else m)+1):
                    later=(0 if many else m-i,p-u)
                    values=[]
                    for j in range(1 if many else min(5-i-u,K-m)+1):
                        for v in range(min(2-p,5-i-j-u)+1):
                            values.append(mul(terms(m,p,i,j,u,v),previous[later][5-i-j-u-v]))
                    choices.append((later,largest((half,parent(largest(values))))))
            tab=[one]
            for s in range(1,6):
                tab.append(largest(mul(c,(tab if key==(m,p) else updated[key])[s-1]) for key,c in choices))
            updated[m,p]=tab
        previous=updated
        # Only one hub survives in this recursive call. Its last
        # group can have at most one four-slot private child.
        solo_input={d:largest(mul(powers(solo,d-i-u),
                       group(mul(powers(ordinary[3],i),powers(ordinary[4],u)),F(1)) if i+u else one)
                       for u in (0,1) for i in range(d+1-u)) for d in (3,4,5)}
        solo=largest((half,parent(solo_input[5])))
        ordinary={d:parent(powers(plain,d)) for d in (2,3,4)}
        before,plain=plain,largest((half,parent(powers(plain,5))))

    def arm(a,b,c,x,y):
        # a,b exclusive contacts on the two roots and c touching both.
        # x,y are 2-bit masks on the private sites. Bit 1 is reduced
        # from the start unless the two-full-budgets option is requested.
        m=K-a-b-c
        q=FRESH**(K-a-c) if many else FRESH**m*SPENT**b
        fresh=(3 if two else 1)&~y
        p=fresh.bit_count()
        f=(fresh&x).bit_count()
        if not x and a+c==1:
            premium=(1+bonus(int(p>0)))*(1+bonus(int(p>1)))-1
            A=parent(mul(powers(before,3-c),scalar(1+q*premium,Q)))
        else:
            A=terms(m+a,p,a,c,f,x.bit_count()-f)
        return mul(A,previous[0 if many else m,p-f][5-a-c-x.bit_count()])
    rows={}
    for x,y in product(range(4),repeat=2):
        if x<y:continue
        for c in range(6-max(x.bit_count(),y.bit_count())):
            for a in range(6-x.bit_count()-c):
                for b in range(6-y.bit_count()-c):
                    if a+b+c<=K:
                        rows[a,b,c,x,y]=width(arm(a,b,c,x,y),arm(b,a,c,y,x))
    return rows

def check(K,two):
    rows = pairbounds(K,two=two)
    cap = F(49999,100000)
    missed = sum(v>=cap for v in rows.values())
    ext = max(rows,key=rows.get)
    print("K,full,patterns,uncertified,worst,width",K,int(two)+1,
          len(rows),missed,ext,rows[ext],float(rows[ext]),flush=True)
    if two and 1<=K<=6:
        assert missed==(9,17,31,51,55,12)[K-1]
    else:
        assert not missed and rows[ext]<F(499983,1000000)


if __name__=="__main__":
    assert __debug__
    for k in map(int,argv[1:] or range(11)):
        check(k,True)
        if 1<=k<=6:
            check(k,False)
