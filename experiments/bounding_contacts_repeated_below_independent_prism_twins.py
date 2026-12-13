"""Power certificates for two nonadjacent twins. Integer checks only.

Floating point suggests a tangent and exponent. Each suggested inequality
is then required to hold on integer powers, including the group tilt.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from sys import argv

import numpy as np

Q = 48
S = 1<<31
H = 21
GRID = 1<<88


@lru_cache(None)
def exponents(size):
    """Each nonempty input row represents i/size for 1 <= i < size."""
    t = np.arange(1,size)/size
    p = t[:,None]*t[None,:]
    return t,p,np.log(p),np.minimum(1,t[:,None]/t[None,:]),tuple(range(1,size))


EXP,P,LOG,RAT,IS = exponents(Q)
ONE = (S,)*(Q-1)


def largest(caps):
    return tuple(map(max,zip(*caps,strict=True)))


def mul(*caps):
    cur = (S,)*len(caps[0]) if caps else ONE
    for c in caps:
        cur = tuple((x*y+S-1)//S for x,y in zip(cur,c,strict=True))
    return cur


def scalar(f,Q=Q):
    EXP,_,_,_,IS = exponents(Q)
    a,b = f.numerator,f.denominator
    r = tuple(ceil(S*float(f)**t)+1 for t in EXP)
    assert all(x**Q*b**i>=S**Q*a**i for i,x in zip(IS,r))
    return r


@lru_cache(None)
def terminal(Q):
    return tuple(max(S,(x*32+32)//33) for x in scalar(F(2),Q))


END = terminal(Q)
HALF = scalar(F(3,2))
UNIT = largest([END,HALF])


@lru_cache(None)
def parent(prod):
    """C_j bounds u/l^(j/Q). Bound (1+u)^(i/Q)/(1+l)."""
    Q = len(prod)+1
    EXP,P,LOG,_,IS = exponents(Q)
    END = terminal(Q)
    d = np.log(np.array(prod)/S)
    z = (d+EXP*LOG)/(1-EXP)
    for _ in range(7):
        v = (1-P)*np.exp(np.minimum(z,30))
        z -= (EXP*np.log1p(v)+(1-EXP)*z-EXP*LOG-d)*(1+v)/(v+1-EXP)
    y = np.exp(np.minimum(z,30))
    x = P*y/(1+(1-P)*y)
    score = EXP[:,None]*np.log1p(y)-np.log1p(x)
    chosen = np.argmin(score,axis=1)
    out = []
    for i,index in zip(IS,chosen):
        j = int(index)+1
        b = ceil(S*y[i-1,j-1])+1
        a = i*j
        den = Q*Q*S+(Q*Q-a)*b
        rhs = pow(prod[j-1],Q)*pow(a,j)
        assert pow(b,Q-j)*pow(den,j)>=rhs
        c = ceil(S*(1+b/S)**(i/Q)*den/(den+a*b))+1
        assert pow(c,Q)*pow(den+a*b,Q)>=pow(S+b,i)*pow(S,Q-i)*pow(den,Q)
        out.append(max(S,min(c,END[i-1])))
    return tuple(out)


@lru_cache(None)
def group(prod,q):
    """Price A*(1+r)/(1+r*A) above, A below, with r <= q."""
    Q = len(prod)+1
    EXP,_,_,RAT,IS = exponents(Q)
    peak = np.minimum(1,(1-RAT)/(RAT*float(q)))
    score = RAT*np.log(np.array(prod)/S)+(1-RAT)*np.log(np.maximum(peak,1.e-99))
    score += np.log((1+float(q))/(1+float(q)*peak))
    score[EXP[:,None]>EXP[None,:]] = np.inf
    out = []
    n,b = q.numerator,q.denominator
    for i,index in zip(IS,np.argmin(score,axis=1)):
        j = int(index)+1
        assert i<=j<Q
        # Max of u^(1-i/j) * (1+q)/(1+q*u) at u=r/s.
        s = n*i
        r = min(s,b*(j-i))
        k = max(S,ceil(S*np.exp(score[i-1,j-1]))+2)
        left = pow(k,j)*pow(b*s+n*r,j)
        right = pow(prod[j-1],i)*pow(S*r,j-i)*pow(n+b,j)*pow(s,i)
        assert left>=right
        out.append(k)
    return tuple(out)


def intercept(row,root):
    # upper u - root^2 * lower l
    Q = len(row)+1
    EXP,_,_,_,_ = exponents(Q)
    num,den = root.numerator**2,root.denominator**2
    y = (np.log(np.array(row)/S)+EXP*np.log(EXP*den/num))/(1-EXP)
    j = int(np.argmin(y+np.log1p(-EXP)))+1
    v = ceil(S*np.exp(y[j-1]))+1
    assert pow(v,Q-j)*pow(S*Q*num,j)>=pow(row[j-1],Q)*pow(j*den,j)
    return F((Q-j)*v,Q*S)


def width(l,r):
    def pick(root):
        den = root**2 - 1 - intercept(l,root) - intercept(r,root)
        assert den>0
        return (root-1)**2/den
    return min(pick(F(s,100)) for s in range(220,232))


def bounds(K,*,repeat=True):
    """K=10 is the top bin, allowing any number >=10."""
    assert 0<=K<=10
    many = K==10
    fresh = range(1 if many else K+1)
    # B[m][s] is a product of s noncontact child factors.
    B = [[mul(*([UNIT]*j)) for j in range(6)] for m in fresh]
    reg = UNIT
    new,spent = END,END
    for dep in range(H):
        updated = []
        for m in fresh:
            choices = []
            for i in range(min(5,K if many else m)+1):
                options = []
                nxt = 0 if many else m-i
                for j in range(1 if many else min(5-i,K-m)+1):
                    regular = B[nxt][5-i-j]
                    if i+j==0:
                        options.append(regular)
                    else:
                        q = 3*F(16,17)**((K if many else m)-i)*F(8,9)**(0 if many else K-m-j)
                        contact = mul(*([new]*i+[spent]*j))
                        options.append(mul(group(contact,q),regular))
                choices.append(largest([HALF,parent(largest(options))]))
            tab = [ONE]
            for s in range(1,6):
                tab.append(largest([mul(c,(updated[m-i] if i and not many and repeat else tab)[s-1])
                                    for i,c in enumerate(choices)]))
            updated.append(tab)
        new = parent(mul(reg,reg,reg))
        spent = parent(mul(reg,reg))
        before,reg = reg,largest([HALF,parent(mul(*([reg]*5)))])
        B = updated

    def arm(a,b,c):
        m = K-a-b-c
        ordinary = B[0 if many else m][5-a-c]
        if not a+c:
            return ordinary
        q = 3*F(16,17)**(K-a-c) if many else 3*F(16,17)**m*F(8,9)**b
        if a+c==1:
            # A single neighbor gives the reciprocal of 1+odds/(1+r).
            direct = parent(mul(*([before]*(3-c)+[scalar(1+q)])))
        else:
            direct = group(mul(*([new]*a+[spent]*c)),q)
        return mul(ordinary,direct)
    data = {}
    for c in range(6):
        for a in range(6-c):
            for b in range(a+1):
                if a+b+c<=K:
                    data[a,b,c] = width(arm(a,b,c),arm(b,a,c))
    return data


if __name__=="__main__":
    total = 0
    max_width = F(0)
    for k in map(int,argv[1:] or range(11)):
        data = bounds(k)
        total += len(data)
        max_width = max(max_width,max(data.values()))
        best = max(data,key=data.get)
        print(k,len(data),best,data[best],float(data[best]),flush=True)

    if not argv[1:]:
        old = bounds(3,repeat=False)
        # Each child product uses at most five divisions, and one tilted
        # group. Each root-to-leaf path meets at most one nontrivial tilt.
        visits = 2*(5**(H+2)-1)//4
        cap = max_width + F(64*visits,GRID)
        print("patterns,forced repeat,with rounding",total,float(max(old.values())),float(cap))
        assert cap<F(4998,10000)
        assert cap/2+F(1,1<<23)<F(1,4)
        assert max(old.values())>F(1,2)
