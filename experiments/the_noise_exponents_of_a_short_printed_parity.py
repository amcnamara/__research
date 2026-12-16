"""Check the support exponents and the rounded public mixture.

The profile grid uses floats as diagnostics only. The coupled mask
counts, including every oversize omission, are exact rationals.
"""
from fractions import Fraction as Q
from math import comb,log
from functools import lru_cache


def exponent(beta):
    d=int(1/beta)
    if d<=1:
        return 2.0
    return d + log((1-beta)/((d-1)*beta))/log(d/(d-1))


def envelope(beta):
    """Nodes are (log-frequency, power cost), joined in log-frequency."""
    g=exponent(beta)
    d=int(1/beta)
    nodes=[(log(j*beta),g-j) for j in range(1,d+1)]
    if nodes[-1][0]<0:
        nodes.append((0.,0.))
    lines=[(g-1,0.)]
    for (u,r),(v,s) in zip(nodes,nodes[1:]):
        c=(r-s)/(v-u)
        lines.append((s+c*v,c))
    assert all(abs(min(h-w*z for h,w in lines)-y)<2e-11 for z,y in nodes)
    return lines


def upper(m,beta):
    """Dyadic subprobabilities on coupled product masks.
    Round the last interpolation weight down in log base two.
    """
    assert m&-m==m and 0<beta<1
    d=int(1/beta)
    scale=4*m
    for j in range(d):
        yield Q(1,4*scale**j),j*beta,(j+1)*beta
    # Round the logarithmic interpolation exponent by comparing powers.
    if d==1:
        denom=scale
    else:
        a=Q(d,d-1)
        b=(1-beta)/((d-1)*beta)
        ell=scale.bit_length()-1
        t=next(i for i in range(ell+1) if a**i>=b**ell)
        denom=scale**(d-1)*2**t
    yield Q(1,4*denom),1-beta,Q(1)


def truncated(m,b,s,t,z):
    """Expected sign for a mask with bias z, dropping |R|>b.
    Each removed bit has probability t. Before removal its sign is -1
    and after removal it is +1. Choose t signed in the first factor.
    """
    # z=mean plus the omitted removed probability for the first mask,
    # z=mean minus that probability for the second mask.
    total=Q(0)
    for i in range(min(b,s)+1):
        left=comb(s,i)*z**(s-i)*t**i
        total+=left*tail(m-s,b-i,abs(t))
    return total


@lru_cache(None)
def tail(n,b,t):
    return sum(comb(n,i)*t**i*(1-t)**(n-i) for i in range(min(n,b)+1))


def gain(m,b,beta,s):
    answer=0
    t=beta/2
    for w,z,h in upper(m,beta):
        assert h-z==beta
        first=truncated(m,b,s,-t,z+t)
        second=truncated(m,b,s,t,h-t)
        answer+=w*(s*second-(m-s)*first)
    return answer/(2*m)


def grid():
    count=0
    maxerr=0
    for denominator in range(3,76):
        for numerator in range(1,denominator):
            beta=Q(numerator,denominator)
            lines=envelope(beta)
            def h(z):
                return min(a-b*log(z) for a,b in lines)
            for i in range(1,201):
                x=i/200
                maxerr=max(maxerr,h(x)-1-h(min(x+beta,1)))
                count+=1
    print("profile grid",count,maxerr)
    assert maxerr<1e-10


if __name__=="__main__":
    grid()
    for m,b,beta in [(8,3,Q(17,32)),(8,3,Q(5,8)),(16,7,Q(9,16)),(16,6,Q(9,16)),
                     (32,15,Q(9,16)),(64,26,Q(9,16)),(64,15,Q(5,16))]:
        a,s=min((gain(m,b,beta,j),j) for j in range(1,m+1))
        print(m,b,beta,s,a if m<=16 else float(a),flush=True)
