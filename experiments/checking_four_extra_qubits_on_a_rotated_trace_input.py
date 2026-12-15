"""Check all names of the four-extra-qubit trace reduction using only NumPy."""
from math import pi, sin, sqrt

import numpy as np


def rotated(law):
    d = len(law)
    rng = np.random.default_rng(1777)
    q = np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
    return (q*np.array(law)) @ q.conj().T


def gates(v, p, s):
    # Apply to all computational inputs. No work or sector selector is initialized.
    d, c = len(v), sqrt(1-s*s)
    cols = np.eye(16*d, dtype=complex).reshape(8,2,d,16*d)
    work = cols[3:6]
    for _ in range(p):
        for op in (v.conj().T,v):
            work[:,0] = op @ work[:,0]
            lo,hi = work[:,0].copy(),work[:,1].copy()
            work[:,0],work[:,1] = c*lo-s*hi,s*lo+c*hi
    work *= -1
    cols[6] *= 1j
    cols[7] *= -1j
    return cols[[2,0,1,5,3,4,6,7]].reshape(16*d,16*d)


def flat_assignment(chord):
    # Minimize 1-c by alternating tight assignments. No spectral order assumed.
    n = len(chord)
    cost = np.ones((n+1,n+1))
    cost[1:,1:] -= chord
    x,y = np.zeros(n+1),np.zeros(n+1)
    left = np.zeros(n+1, dtype=int)
    for i in range(1,n+1):
        left[0] = i
        slack = np.full(n+1,np.inf)
        used = np.zeros(n+1,dtype=bool)
        previous = np.zeros(n+1,dtype=int)
        col = 0
        while left[col]:
            used[col] = True
            row = left[col]
            loss = cost[row] - x[row] - y
            better = (loss < slack) & ~used
            slack[better] = loss[better]
            previous[better] = col
            col = np.argmin(np.where(used,np.inf,slack))
            step = slack[col]
            x[left[used]] += step
            y[used] -= step
            slack[~used] -= step
        while col:
            old = previous[col]
            left[col] = left[old]
            col = old
    assert sorted(left[1:]) == list(range(1,n+1))
    assert np.min(cost[1:,1:] - x[1:,None] - y[None,1:]) > -1e-11
    val = np.mean(chord[left[1:]-1,np.arange(n)])
    assert abs(1-val - np.mean(x[1:]+y[1:])) < 1e-11
    return val


def group_means(v, s, power):
    d = len(v)
    mat = gates(v,power,s)
    assert abs(mat.conj().T @ mat - np.eye(16*d)).max() < 2e-13
    assert abs(mat.trace()) < 1e-12
    z = np.linalg.eigvals(mat)
    C = abs(z[:,None]-z)/2
    roots = np.exp((2j*pi/3)*np.arange(3))
    anchor = np.array([np.flatnonzero(abs(z-r)<1e-7) for r in roots])
    plus,minus = [np.flatnonzero(abs(z-r)<1e-7) for r in (1j,-1j)]
    assert anchor.shape == (3,2*d) and len(plus) == len(minus) == 2*d
    # At p=2 and the threshold, movers can coincide exactly with +/-i.
    # This routine is called on p=1 only, where the groups are separated.
    assert power == 1
    moving = np.setdiff1d(np.arange(len(z)),np.r_[anchor.ravel(),plus,minus])
    group = np.argmin(abs(z[moving,None]+roots),axis=1)
    lower = 4*d
    price = np.ones(len(z))
    law = np.zeros_like(C)
    for j,spots in enumerate(anchor):
        names = moving[group == j]
        assert len(names)==2*d
        f = C[names,spots[0]]
        t = sqrt(np.mean(f*f))
        price[spots] = t
        price[names] = f*f/t
        lower += 4*d*t
        law[np.ix_(names,spots)] = 1/len(spots)
        law[np.ix_(spots,names)] = f**2 / sum(f**2)
    law[plus,minus] = law[minus,plus] = 1
    bound = lower/len(z)
    assert abs(bound-price.mean()) < 1e-11
    def value():
        assert abs(law.sum(axis=1)-1).max() < 1e-11 and law.min() >= 0
        return np.sum(C*np.sqrt(law*law.T))/len(z)
    assert abs(value()-bound) < 1e-11
    gap = C*C - np.outer(price,price)
    if gap.max() <= 1e-10:
        return bound,0.
    a,b = np.unravel_index(gap.argmax(),gap.shape)
    if a in plus or a in minus:
        a,b = b,a
    assert a in moving and (b in plus or b in minus)
    delta = gap[a,b]
    p = delta/4
    q = p*C[a,b]**2
    law[a] *= 1-p
    law[b] *= 1-q
    law[a,b],law[b,a] = p,q
    gain = value()-bound
    assert gain > delta**2/(8*len(z))
    # Independently reprice this off-threshold example. Share the tightest
    # mover of each of the two affected sectors between anchors and padding.
    assert d == 4 and s == .14
    mass = np.zeros_like(C)
    pads = np.r_[plus,minus]
    for j,spots in enumerate(anchor):
        names = moving[group == j]
        f2 = C[names, spots[0]]**2
        rates = C[np.ix_(names,pads)]**2
        cap = np.min(f2[:,None]/rates)
        t = min(sqrt(f2.mean()),cap)
        price[spots],price[names] = t,f2/t
        send = price[names].copy()
        surplus = send.sum()-t*len(spots)
        if surplus > 1e-10:
            i,k = np.unravel_index((f2[:,None]/rates).argmin(),rates.shape)
            side = plus if pads[k] in plus else minus
            mass[names[i],side] = surplus/len(side)
            send[i] -= surplus
        mass[np.ix_(names,spots)] = send[:,None]/len(spots)
    residue = 1 - mass[:,plus].sum(axis=0)
    mass[np.ix_(plus,minus)] = residue[:,None]/len(minus)
    mass += mass.T.copy()
    residual = np.outer(price, price) - C*C
    assert residual.min() > -1e-11 and mass.min() >= 0
    assert abs(residual*mass).max() < 1e-11
    assert abs(mass.sum(axis=1)-price).max() < 1e-11
    law = mass / price[:,None]
    assert abs(value()-price.mean()) < 1e-11 and value()-bound > gain
    print("redirected gain %.12g sharp gain %.12g" % (gain,value()-bound))
    return bound,value()-bound


def check(law,s,expect):
    v = rotated(law)
    x = v.trace().real / len(v)
    a,better = group_means(v,s,1)
    mat = gates(v,2,s)
    assert abs(mat.conj().T@mat-np.eye(len(mat))).max() < 2e-13
    assert abs(mat.trace()) < 1e-12
    z = np.linalg.eigvals(mat)
    f = flat_assignment(abs(z[:,None]-z)/2)
    high = f-(1-3*s*s*(1+x)/4)
    assert bool(better) == expect[0] and (high>1e-10) == expect[1]
    for val,flat in [(f,True),(a,False)]:
        if not flat and better or flat and expect[1]:
            continue
        for noise in (0,1e-5,-1e-5,1e-3,-1e-3):
            y = np.clip((4*(val+noise)-1)/3,0,1)
            ans = (1-(y if flat else 2*y*y-1))/s**2 - 1
            assert abs(ans-x) <= abs(noise)*(4 if flat else 16)/(3*s*s) + 1e-10
    return [a,f,better,high]


if __name__ == "__main__":
    assert 83739**2 + 11020**2 == 84461**2
    boundary = sin(pi/24)
    for s in [80/1601,11020/84461,boundary]:
        vals = {}
        for zs in [[1,-1],[1j,1j],[1,-1,1,1],[1,1,1j,-1j],[-1,-1,1,-1],
                   [-1,-1,-1j,1j],[1],[-1],[.6+.8j,.6-.8j]]:
            key = np.mean(zs).real
            got = check(zs,s,(False,False))
            assert max(abs(np.array(vals.setdefault(key,got))-got)) < 1e-11
        print("sine %.10f" % s, "A1 F2 at real trace zero",np.round(vals[0][:2],10))
    for zs,fail in [([1],(False,True)),([1]+[-1]*3,(True,True)),
                    ([1j,1j],(False,False))]:
        print("sine .14",zs,"A1 F2 price gains",np.round(check(zs,.14,fail)[2:],12))

    anchor = check([1,-1,-1,-1],.14,(True,True))
    for flat in (False,True):
        score = anchor[1] if flat else anchor[0]+anchor[2]
        y = (4*score-1)/3
        x = (1-(y if flat else 2*y*y-1))/.14**2-1
        assert -1 < x < -.5004
        match = check([x+1j*sqrt(1-x*x)]*4,.14,(False,False))
        assert abs(match[int(flat)] - score) < 1e-11
        print("collision", "F2" if flat else "A1",
              "trace -.5 vs %.12f score %.12f" % (x,score))
