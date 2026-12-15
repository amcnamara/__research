"""Literal product observables with a nonuniform prior, including padding."""
from math import pi, sqrt, log
from itertools import product
import numpy as np
import mpmath as mp


def star(a,b):
    assert 0 < a <= b and b%2==0 and b<3*a/2
    z = complex(-a/b,sqrt(1-(a/b)**2))
    return np.array([1]*a+[z]*(b//2)+[z.conjugate()]*(b//2))


def test(z,a,amps,edges):
    n,d = len(z),len(amps)
    b = n-a
    prior = np.array(amps,dtype=float)
    prior /= np.linalg.norm(prior)
    slots = np.arange(n*d).reshape(d,n)
    left,right = slots[:,:a].ravel(),slots[:,a:].ravel()
    both = np.r_[left,right]
    weights = np.repeat(prior,n)[both]
    phases = np.tile(z,d)[both]
    f = min(abs(x-y)/2 for x,y in product(z[:a],z[a:]))
    A = 2*f*sqrt(a*b)/n
    rho = max(abs(x-y)/2 for x,y in product(z[a:],repeat=2))/(f*sqrt(a/b))
    assert rho<1 and np.allclose(z[:a],1)
    P,Q = (weights[:a*d]**2)/a,(weights[a*d:]**2)/b
    X = np.zeros((n*d,n*d),dtype=complex)
    Y = np.zeros((n*d,n*d))
    internal = [0,0]
    for i,j in edges:
        assert i!=j and not Y[i].any() and not Y[j].any()
        w = 1-phases[i].conjugate()*phases[j]
        X[i,j] = w.conjugate()/abs(w) if w else 1
        X[j,i] = X[i,j].conjugate()
        Y[i,j] = Y[j,i] = 1
        if (i<a*d)==(j<a*d):
            internal[int(i>=a*d)] += 1
    # A tensor B acts on the bipartite coefficient matrix R by A R B^T.
    def score(ray):
        R = np.diag(weights*ray/sqrt(n))
        return np.vdot(R,X@R@Y.T).real
    actual = (score(1)-score(phases))/2
    M = Y[:a*d,a*d:]
    S = np.sum(M*(np.sqrt(P)[:,None]-np.sqrt(Q)[None,:])**2)
    Z = P@(1-M.sum(axis=1))+Q@(1-M.sum(axis=0))
    refunded = actual - A*(1-(S+Z)/2)
    upper = A*rho*Z/2
    assert -1e-11 <= refunded <= upper+1e-11
    assert abs((A-actual)-A/2*(S+(1-rho)*Z)-(upper-refunded))<1e-11
    return np.array([A,actual,S,Z,refunded,upper]),internal


def both(a,b,amps):
    d = len(amps)
    u = a*d
    full = [(i,i+u) for i in range(u)]
    active = list(full)
    # Match conjugate phases in the unused tail for every prior position.
    for k in range(d):
        for j in range(b//2):
            i = k*b+j
            if i>=u:
                active.append((u+i,u+i+b//2))
    # Also allow nonpaying internal and unused slots in both groups.
    partial = [(0,1)]+active[3:]
    return full,active,partial


def positive_root(b,k):
    # All labels at the same distance from label 1 receive equal amplitudes.
    B = mp.sqrt(b)
    def residual(theta):
        return ((2*mp.cos(theta)-2/B)*mp.sin((k+1)*theta)
                -(1-mp.mpf(1)/b)*mp.sin(k*theta))
    lo,hi = mp.mpf(0),mp.pi/(k+1)
    for _ in range(170):
        mid = (lo+hi)/2
        if residual(mid)>0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def levels():
    mp.mp.dps = 65
    x = mp.findroot(lambda x:x*mp.tanh(x)-2,2)
    print("critical",*[mp.nstr(t,17) for t in (x,mp.exp(2*x),2*mp.pi**2*x*x/mp.cosh(x))])
    for b in (3,7,63):
        A = 2*mp.sqrt(b)/(b+1)
        limit = A*mp.pi**2*mp.log(b)**2/2
        delta = 2*mp.sqrt(b)/(mp.sqrt(b)-1)
        for k in (1,2,10,1000,10000,10**7):
            t = positive_root(b,k)
            score = A*mp.cos(t)
            if b**min(k,3)<=64 and k<=2:
                r = [0]+[j for j in range(1,k+1) for _ in range((b-1)*b**(j-1))]
                prior = [float(mp.sin((k+1-j)*t)/mp.sqrt(b)**j) for j in r]
                physical,_ = test(np.array([1]+[-1]*b),1,prior,[(i,i+len(r)) for i in range(len(r))])
                assert abs(physical[1]-score)<1e-12
            scaled = (A-score)*(k*mp.log(b))**2
            if k>=10000:
                print("radial",b,k,mp.nstr(scaled,14),mp.nstr(k*(1-scaled/limit),12))
            if k==10**7:
                assert abs(k*(1-scaled/limit)-2*delta)<1e-4


if __name__=="__main__":
    levels()
    for a,b in [(14,18),(26,38)]:
        z = star(a,b)
        assert abs(sum(z))<1e-12
        amps = [8,5,4,3,2,1,1,1]
        print("orthogonal",a,b,pi**2*sqrt(2*a/(a+b))*log(b/a)**2/2)
        for edges in both(a,b,amps):
            row,used = test(z,a,amps,edges)
            print("internal",used,"unused",len(z)*len(amps)-2*len(edges),[round(float(v),9) for v in row])
        padded = amps+[0]
        test(z,a,padded,both(a,b,padded)[1])
    z = np.array([1]+[-1]*63)
    for amps in [[4,1],[4,1,0],[5,4,2,1]]:
        vals,_ = test(z,1,amps,both(1,63,amps)[0])
        print("opposite",amps,[round(float(v),9) for v in vals])
