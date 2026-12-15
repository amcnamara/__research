"""Exercise determinant-one contacts, ties, dyadic rounding and the lost mass.

The tests use small arrays even with very many underlying phase labels.
"""
from itertools import combinations, product
from math import log, pi, sqrt
import mpmath as mp
import numpy as np


def frame(s,n,h=0):
    s,n = np.array(s,float),np.array(n,float)
    x,y = s+h*n,n+h*s
    return np.array([[x[0],-y[1]],[x[1],y[0]]])/sqrt(x@y)


def normalize(Y,p):
    M = sum(t*F@F.T for t,F in zip(p,Y))
    vals,vecs = np.linalg.eigh(M)
    detroot = sqrt(np.prod(vals))
    T = (vecs*np.sqrt(detroot/vals))@vecs.T
    return T@Y,p/detroot


def check(Y,price,strict):
    delta = np.zeros((len(Y),len(Y)))
    assert np.allclose(np.linalg.det(Y),1,atol=1e-13,rtol=0)
    for i,j in product(range(len(Y)),repeat=2):
        R = np.linalg.solve(Y[i],Y[j])
        if i!=j and strict:
            assert abs(R).max()<1
        assert abs(R).max()<1+1e-12
        delta[i,j] = (R[0]@R[0]-R[1]@R[1])/2
    assert (delta**2+delta.T**2).max()<=9/16+1e-12
    s = (Y**2).sum(axis=1)
    assert np.max(abs(delta@price-(s[:,1]-s[:,0])/2))<1e-12
    X = np.log(s[:,1]/s[:,0])/2
    L = price.sum()
    assert price@(X**2)<=min(4*L**3/27,2*(1-L))+1e-12
    z = (Y[:,0,:]+1j*Y[:,1,:])**2/s
    w = price[:,None]*s/2
    assert abs(w.sum()-1)+abs(z.ravel()@w.ravel())<1e-13
    return z.ravel(),w.ravel(),2*pi*pi*(price@(X**2))


def restore(z,w,bits):
    N = 1<<bits
    counts = [round(N*v) for v in w]
    counts[0] += N-sum(counts)
    u = np.array(counts)/N
    assert min(counts)>0
    i,j = max(combinations(range(len(z)),2),
              key=lambda ij:abs((z[ij[0]]*z[ij[1]].conjugate()).imag))
    R = -sum(v*t for k,(v,t) in enumerate(zip(u,z)) if k not in (i,j))
    cos = (abs(R)**2+u[i]**2-u[j]**2)/(2*u[i]*abs(R))
    assert abs(cos)<1
    sign = np.sign((z[i]/R).imag)
    v = z.copy()
    v[i] = R/abs(R)*complex(cos,sign*sqrt(1-cos**2))
    v[j] = (R-u[i]*v[i])/u[j]
    assert abs(v@u)<1e-13 and max(abs(abs(v)-1))<1e-12
    mates = np.arange(len(v))^1
    half = abs(v[:,None]-v[None,:])/2
    t = abs(v-v[mates])/2*np.sqrt(u[mates]/u)
    ratio = half/np.sqrt(np.outer(t,t))
    assert all(abs(ratio[i,i^1]-1)<1e-13 for i in range(len(v)))
    slack = max(ratio[i,j] for i in range(len(v)) for j in range(len(v)) if j!=(i^1))
    assert slack<1
    return np.sum(t*u*np.log(u/u[mates])**2)*pi*pi/2,slack


def contacts():
    total = 0
    worst = 0
    top = 0
    p = np.array([.25,.5,.25])
    for a,b in combinations([0,.25,.5,.75,1],2):
        for X in [[([1,1],[x,1-x]) for x in (a,b)],
                  [([1,x],[1,0]) for x in (a,b)] if a>0 else []]:
            if not X:
                continue
            forms = [([1,0],[1,0])]+X
            for eps in (0,1/4,1/16,1/64,1/256):
                Y = np.array([frame(s,n,eps) for s,n in forms])
                for pw in (p,np.roll(p,1),np.roll(p,2)):
                    T,l = normalize(Y,pw)
                    z,w,C = check(T,l,eps>0)
                    if eps>0:
                        val,slack = restore(z,w,44)
                        assert abs(C-val)<1e-9
                        worst = max(worst,slack)
                        total += 1
                    top = max(top,C)
    print("restorations",total,"largest relative cross",round(float(worst),12),
          "largest coefficient",round(float(top),10))


def lower(a,b,c):
    assert ((a+b+2*c) & (a+b+2*c-1))==0
    r = b/a
    u = (b-a)/(2*c)
    g = sqrt(1-u*u)
    z = np.array([1,-1,complex(u,g),complex(u,-g)])
    count = np.array([a,b,c,c])
    assert abs(z@count)<1e-13*sum(count)
    t = np.array([sqrt(r),1/sqrt(r),g,g])
    ratio = abs(z[:,None]-z[None,:])/2/np.sqrt(np.outer(t,t))
    assert all(abs(ratio[i,i^1]-1)<1e-13 for i in range(4))
    discount = ratio[:2,2:].max()
    assert discount<1
    # Check the original finite certificate with a nonzero internal refund.
    q = count*t/sum(count)
    # Allocate half the smaller group count, allowing leftover slots.
    W = np.zeros((4,4))
    for i,j in [(0,1),(2,3),(0,2),(1,3)]:
        W[i,j] = W[j,i] = min(count[i],count[j])/2
    assert np.all(W.sum(axis=1)<=count)
    W /= np.sqrt(np.outer(count,count))
    paid = np.sum(W*ratio*np.sqrt(np.outer(q,q)))
    Z = q[1]*(1-min(a,b)/(2*b))+q[0]*(1-min(a,b)/(2*a))
    assert abs(q[0]-q[1])<1e-14
    assert q.sum()-paid >= (1-discount)*Z-1e-13
    print("four phases",a,b,c,"discount",round(float(discount),10),
          "coefficient",round(pi*pi*sqrt(a*b)*log(r)**2/sum(count),10))


def round_fraction(x,y):
    return (2*x+y)//(2*y)


def frequencies(K,r):
    a,b = divmod(K,r)
    return [(a,r-b),(a+1,b)]


def constants():
    mp.mp.dps=50
    R = mp.findroot(lambda r:4*(4-r)-(4+r)*mp.log(r),2.5)
    L = mp.findroot(lambda t:2*(1-t)-4*t**3/27,.938)
    print("extremes",*[mp.nstr(v,17) for v in
          (R,mp.pi**2*(4-R)*mp.log(R)**2/(6*mp.sqrt(R)),4*(1-L)*mp.pi**2)])
    # Test larger original dimensions than the prior and the reduced table.
    for bits in (1024,4096,65536):
        e = ((bits+1)**8-1).bit_length()
        bins = 1<<(e+3)
        m = bins<<e
        K = 4*m<<(2*e)
        D = 1<<bits
        N = 1<<(2*bits)
        assert N>D>K>m and not N%m and not D%K
        # Any m successive rounding errors in a row have total ≤ m/K.
        assert m*(1<<(2*e))<=K
        # Run-length counts for an orthogonal star before and after rounding.
        # Each label sends uniformly into its partner group. Rowwise round
        # into K equal units, keeping the deficit in the first destinations.
        aa = (N//10) & ~1
        old = (aa,N//4,(N-aa-N//4)//2)
        short = [round_fraction(m*x,N) for x in old[:2]]
        short += [(m-sum(short))//2]
        short += [m-sum(short)]
        assert sum(abs(N*x-m*y) for x,y in zip(short,old+(old[2],)))<=4*N
        u = mp.mpf(old[1]-old[0])/(2*old[2])
        chord = [1,mp.sqrt(1-u*u)]
        C = mp.mpf(0)
        for k in (0,1):
            a,b = short[2*k:2*k+2]
            # Ordered pairs in each count stratum, including reverse moves.
            for x,nx in frequencies(K,b):
                for y,ny in frequencies(K,a):
                    C += 2*chord[k]*nx*ny*mp.sqrt(mp.mpf(x)*y)*mp.log(mp.mpf(x)/y)**2/(K*m)
        assert abs(C-2*mp.sqrt(mp.mpf('.10')*mp.mpf('.25'))*mp.log(mp.mpf('2.5'))**2)<mp.mpf('1e-36')
        print("bit counts",bits,"grid",e,"table",m.bit_length()-1,
              "copies",K.bit_length()-1,"profile",(D//K).bit_length()-1)


if __name__=="__main__":
    contacts()
    for args in [(3,7,11),(8,18,19),(11,29,44),(25,63,84)]:
        lower(*args)
    constants()
