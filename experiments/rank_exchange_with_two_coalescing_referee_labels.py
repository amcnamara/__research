"""Independent check of the fixed and shrinking referee-angle charges."""
from math import cos, log, pi, sin, sqrt, tan
import numpy as np


def root(a):
    lo, hi = 0., pi
    for _ in range(100):
        z = (lo+hi)/2
        if z*tan(z/2) < a:
            lo = z
        else:
            hi = z
    return (lo+hi)/2


def physical(k, angle, phase, full):
    # Enumerate actual occupied cells, ordering the common work by level.
    d = (4**k-1)//3
    level = np.repeat(np.arange(k), 4**np.arange(k))
    prior = np.sqrt(4.**(-level)/k)
    x = np.r_[prior, np.tile(prior/2, 4)]/sqrt(2)
    left = np.arange(5*d) < d
    if full:
        ix = np.r_[4*d+np.arange(d), np.arange(4*d)]
    else:
        index = np.r_[level, 1+np.tile(level, 4)]
        goal = np.r_[1+np.tile(level, 4), level]
        ix = np.empty_like(index)
        ix[np.argsort(index, kind="stable")] = np.argsort(goal, kind="stable")
        assert (goal[ix] == index).all()
    right = ix < 4*d
    # Input labels 0 (singleton) and 1 (quadruple), the target reversed.
    y = np.r_[np.tile(prior/2, 4), prior][ix]/sqrt(2)
    assert np.array_equal(x, y)
    rays = np.array([[cos(angle/2), sin(angle/2)],
                     [cos(angle/2), -sin(angle/2)]])
    X = np.zeros((len(x), len(x), 2), complex)
    i = np.arange(len(x))
    X[i,i] = x[:,None]*rays[1-left.astype(int)]
    Y = np.zeros_like(X)
    Y[i,i] = y[:,None]*rays[1-right.astype(int)]
    P = np.diag(left.astype(float))
    if phase:
        # Independent complex rotations on each side. Never touch the referee.
        u = np.eye(len(x), dtype=complex)
        v = u.copy()
        for j in range(d):
            z = [j, d+j]
            u[np.ix_(z,z)] = [[cos(phase), 1j*sin(phase)], [1j*sin(phase), cos(phase)]]
            v[np.ix_(z,z)] = [[cos(phase), -sin(phase)], [sin(phase), cos(phase)]]
        X = np.einsum('ab,bcr,dc->adr',u,X,v,optimize=True)
        P = u@P@u.conj().T
    Q = np.diag(right.astype(float))
    # Compare both weighted central gaps and take the actual game projection.
    X, Y = X.reshape(len(x),-1), Y.reshape(len(x),-1)
    e = np.linalg.norm(X-Y)
    for Z in (X,Y):
        assert sin(angle)*np.linalg.norm((P-Q)@Z) <= e+2e-14
    inverse = np.argsort(ix)
    response = X.reshape(len(x),len(x),2)[inverse,:][:,inverse].reshape(5,d,5,d,2)
    target = rays[[0,0,0,0,1]]*np.array([.5,.5,.5,.5,1.])[:,None]/sqrt(2)
    final = np.einsum('ir,iaibr->ab',target,response)
    assert abs(prior@final.diagonal()-np.vdot(Y,X)) < 1e-14
    assert abs(np.vdot(Y,X)) <= np.linalg.norm(final)+2e-14
    # First variation in (6) using a shifted cosine equal to 1 and -1 at the ends.
    lam = x*x
    t = -pi*np.log(2*k*lam)/(k*log(4))
    f, df = lam*np.cos(t), np.cos(t)+pi*np.sin(t)/(k*log(4))
    coeff = np.diag(left*df)
    if phase:
        coeff = u@coeff@u.conj().T
    diff = f[right].sum()-f[left].sum()
    residue = diff-2*np.vdot(coeff@X,Y-X).real
    assert abs(residue) <= 50*(e/sin(angle))**2
    if not full and not phase:
        assert abs(e**2 - 4*sin(angle/2)**2/k) < 2e-14
        assert abs(residue + cos(angle)/k) < 2e-14
    return e, np.linalg.norm(final)**2, abs(residue)/e**2


def trial(k, angle):
    rho = 2*sin(angle/2)**2
    n = k+log(1-4.**(-k),4)-log(3,4)
    z = root(n*rho)
    j = (np.arange(k)+.5)/k-.5
    x = np.cos(z*j)
    x /= np.linalg.norm(x)
    e2 = np.diff(x)@np.diff(x)+rho*(x[0]**2+x[-1]**2)
    # Unnormalized residual after projecting on the genuine target.
    out = (np.r_[cos(angle)*x[0],x[:-1]]+np.r_[x[1:],cos(angle)*x[-1]])/2
    assert abs(1-e2/2-out@x)<1e-13
    assert 1 >= out@out >= (out@x)**2-1e-13
    return n*sqrt(e2)/z


if __name__ == '__main__':
    np.set_printoptions(precision=9)
    for k in (1,2,3,4):
        for angle in (.4, 1/(k*log(4))):
            for full in (False,True):
                a = [physical(k,angle,t,full) for t in (0.,.17,.79)]
                if not full:
                    print("levels", k, "angle %.6f" % angle, "error %.8f win %.9f ratio %.7f" % a[0])
    for k in (32,256,2048,16384,131072):
        norm = [trial(k,r) for r in (.4, 1/sqrt(k), 1/(k*log(4)))]
        print("asymptotic ratios", k, np.array(norm))
    assert max(abs(x-1) for x in norm)<.0001
