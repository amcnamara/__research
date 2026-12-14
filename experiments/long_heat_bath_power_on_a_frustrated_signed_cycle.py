"""All-work moments on a signed cycle after one long uniform scan.

The transfer keeps an ordered pair of Fourier supports, differing by
the queried edge set or its complement. Integer pairs denote a+b sqrt(2).
No target word is used to choose the angle, phase or length.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import sin, acos, sqrt, pi


def steps(d, n):
    return round(pi/2*n*sin(acos(1-d/(8*n))))


def transfer(d, marks, wrap):
    """Sum over all sets of exactly marks observed edges, including signs.

    At edge i the first polynomial has exponent a, the second a'=a xor j xor wrap.
    The boundary bit at site i is the change in a between adjacent edges.
    """
    states = {(r,s,r,s,0,0,0,0):(1,0) for r in range(2) for s in range(2) if s<=marks}
    for i in range(d):
        nxt = defaultdict(lambda: (0,0))
        for (r,s,prev,old,count,k,h,m),(x,y) in states.items():
            for j in range(1+min(1,marks-count)):
                left = count+j
                if left+d-i-1 < marks or (i==d-1 and j!=s):
                    continue
                for a in range(2):
                    if i==d-1 and a!=r:
                        continue
                    k0 = a^prev
                    h0 = k0^j^old
                    name = (r,s,a,j,left,k+k0,h+h0,m+(j^old))
                    u,v = nxt[name]
                    sign = 1-2*a
                    if j^wrap:
                        # Remove i, whose total power is fixed; 4 w_0 conjugate(w_1)=i sqrt(2).
                        u += 2*sign*y
                        v += sign*x
                    else:
                        u += 2*x+2*sign*y
                        v += 2*y+sign*x
                    nxt[name] = (u,v)
        states = nxt
    out = defaultdict(lambda:(0,0))
    for (r,s,a,j,c,k,h,m),(x,y) in states.items():
        assert (r,s,c)==(a,j,marks) and abs(k-h)<=2*marks
        u,v = out[k,h,m]
        out[k,h,m] = u+x,v+y
    return out


def power(k, n, t):
    # A T + B ST, with common denominator n**t.
    a,b = 1,0
    for _ in range(t):
        a,b = -n*b,n*a+(2*n-k)*b
    return a,b


def arc(k,h,j,n,powers):
    # j=Hamming distance between site Fourier labels, denominator 2n*n**(2t).
    a,b = powers[k]
    c,e = powers[h]
    return 2*n*a*c+(2*n-k)*b*c+(2*n-h)*a*e+(2*n-j)*b*e


def moment(d,n,t,marks,negative):
    assert marks in (0,2) and not d%2
    powers = [power(k,n,t) for k in range(d+1)]
    x=y=0
    for wrap in (0,1):
        diff = d-marks if wrap else marks
        sign = (-1)**(diff//2 + (negative and wrap))
        for (k,h,m),(v,w) in transfer(d,marks,wrap).items():
            c = sign*arc(k,h,m,n,powers)
            x += v*c
            y += w*c
    den = 4**d*2*n**(2*t+1)
    return x,y,den


def variance(d,n,t,negative=True):
    x,y,den = moment(d,n,t,0,negative)
    assert x==den and y==0
    x,y,den = moment(d,n,t,2,negative)
    # Var = (d + 2 sum_{i<j} E h_i h_j)/(4d^2).
    return F(d*den+2*x,4*d*d*den), F(2*y,4*d*d*den)


def above(x,y,low):
    a = x-low
    if a>=0 and y>=0:
        return bool(a or y)
    if a<0 and y<0:
        return False
    return a*a > 2*y*y if a>0 else 2*y*y > a*a


def direct(d,n,t):
    import numpy as np
    ids = np.arange(1<<d)
    k = np.array([x.bit_count() for x in ids])
    f = k[ids ^ (((ids<<1)&((1<<d)-1))|(ids>>(d-1))) ^ 1]

    def H(x):
        for j in range(d):
            x = (x*np.where(ids>>j&1,-1,1)+x[ids^1<<j])/sqrt(2)
        return x

    u = H(np.exp(1j*pi/4*f))/sqrt(1<<d)
    assert abs(k@abs(u)**2-d/4)<1e-10
    z = 1-k/(2*n)
    v = np.arccos(z)
    w = np.sin(v*t)/np.where(k==0,1,np.sin(v))
    w[0]=t
    a,b = H(u*(np.cos(v*t)-z*w)),H(u*w)
    mass = abs(a+b)**2*(1-d/(4*n))
    for i in range(d):
        mass += abs(a+b[ids^(1<<i)])**2/(4*n)
    assert abs(mass.sum()-1)<1e-10 and abs(mass@(f/d)-.5)<1e-10
    return mass, f


def runs():
    for d in (6,8,12,16,116):
        n = (118*d//58+1) if d%58==0 else 2*d+3
        t = steps(d,n)
        x,y = variance(d,n,t)
        val = float(x)+sqrt(2)*float(y)
        assert above(x,y,F(1,36))
        if d<100:
            m,f = direct(d,n,t)
            assert abs(m@(f/d-.5)**2-val)<1e-10
        # Symmetric distribution under the alternating-site complement.
        # P(F/d<=1/3)>=9/4*(Var-1/36).
        print('cycle sites, all sites, calls, variance, one-tail lower', d,n,t,val,9/4*(val-1/36))
        if d==116:
            assert n==237 and t==128 and above(x,y,F(1,36)+F(4*72,9000))
            for k in range(1,500):
                if not above(x,y,F(1,36)+F(4*k,9000)):
                    print('exact rational lower',k-1,'/1000')
                    break


if __name__ == '__main__':
    runs()
