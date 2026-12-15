"""Full-reference trace tests, the common map, and repeated amplification."""
from fractions import Fraction as F
from math import sqrt, comb
import numpy as np


def entropy(state,keep):
    order = list(keep)+[i for i in range(state.ndim) if i not in keep]
    count = np.prod([state.shape[i] for i in keep])
    s = np.linalg.svd(state.transpose(order).reshape(count,-1),compute_uv=False)
    w = s[s>1e-12]**2
    return -w@np.log2(w)


def tag(p):
    # A tag, sent qubit M, B tag, reference. The inactive input is fixed.
    x = np.zeros((2,2,2,3))
    x[0,0,0,0] = sqrt(1-p)
    x[1,0,1,1] = sqrt(.8*p)
    x[1,1,1,2] = sqrt(.2*p)
    def half(y):
        return (entropy(y,(1,2))+entropy(y,(2,3))-entropy(y,(2,))-
                entropy(y,(1,2,3)))/2
    bit = -.8*np.log2(.8)-.2*np.log2(.2)
    assert abs(half(x)-p*bit)<1e-12
    # Dropping the sender tag can leave correlations between the sectors.
    if 0<p<1:
        assert half(x.sum(axis=0,keepdims=True))>half(x)+1e-10


def trace(p):
    # A direct sum basis for the two untouched reference tags. The positive
    # effect has two nontrivial eigenvalues and is not a projector.
    E = np.diag([0.,.95,.35,0.])
    b = np.array([1.,0.,0.,0.])
    a = np.array([0.,sqrt(7/8),sqrt(1/8),0.])
    f = np.eye(4)[3]
    q = a@E@a
    u = E@a/sqrt(q)
    assert abs(q-7/8)<1e-13 and np.linalg.norm(u)<1
    assert min(np.linalg.eigvalsh(E-np.outer(u,u)))>-1.e-13
    ideal = sqrt(p)*a+sqrt(1-p)*b
    eps = sqrt(p)/8
    def distance(x):
        return abs(np.linalg.eigvalsh(x)).sum()/2
    chosen = 0
    for angle in (0.,.01,.05,.15,.6,1.57):
        for leak in (0.,.05,.12,.4,1.):
            live = sqrt(p)*(np.cos(angle)*a+np.sin(angle)*f)
            first = sqrt(1-p)*b+sqrt(1-leak)*live
            rho = np.outer(first,first)+leak*np.outer(live,live)
            assert abs(np.trace(rho)-1)<1e-12
            dist = distance(rho-np.outer(ideal,ideal))
            q2 = np.trace(rho@E)/p
            assert sqrt(p*(1-p))*(sqrt(q)-sqrt(max(q2,0)))<=dist+1e-12
            assert p*(q-q2)<=dist+1.e-12
            if dist<=eps:
                assert q2>=5/8
                chosen+=1
    # A completely wrong active answer costs order sqrt(p) on the coherent
    # reference but only p if the reference flag is dephased.
    wrong = sqrt(p)*f+sqrt(1-p)*b
    delta = np.outer(wrong,wrong)-np.outer(ideal,ideal)
    assert abs(distance(delta)-sqrt(p*(2-p)))<1e-12
    delta[0,:] = delta[:,0] = 0.
    assert abs(distance(delta)-p)<1e-12
    return chosen


def reused(N,m):
    # One primary pair and N-1 spare pairs reused. Each pair is either
    # eta or an orthogonal bit error on eta. Track the PER PATTERN amplitude
    # by first defect bit b and number of other defects h. The shared
    # cyclic mean is determined by the total defect count.
    assert m%2==1 and N>m
    cells = {(0,0):1}
    scale = 1
    for step in range(m-1):
        active = {(1-b,h):z for (b,h),z in cells.items()}
        def image(b,h):
            t = b+h
            val = (N*active.get((b,h),0)
                   -2*((N-t)*active.get((0,t),0)+t*active.get((1,t-1),0)))
            return -val if step%2 else val
        cells = {(b,h):image(b,h) for b in range(2) for h in range(step+2)}
        scale *= N
        assert sum(comb(N-1,h)*z**2 for (_,h),z in cells.items())==scale**2
    # Conjugate the last flag switch away, so the ideal output is the
    # initial all-clean state in these coordinates.
    dist2 = 2-2*F(cells[0,0],scale)
    fresh2 = F(4*(m-1),N)
    assert dist2>fresh2
    print("N,m",N,m,"reused %.8f fresh bound %.8f"%(sqrt(dist2),sqrt(fresh2)))


def common():
    # A d-level transfer. The two costs for b/d times the identity
    # are b and b/d. Each basis input can instead use a single projector.
    d,b = 128,52
    V = np.eye(d)*sqrt(b/d)
    def cost(X):
        T = X.T@X
        return min(np.diag(T)), np.trace(T), np.linalg.norm(T,2)
    assert np.allclose(cost(V),(b/d,b,b/d))
    for j in range(d):
        X = np.eye(d)[[j]]
        assert cost(X)==(0,1,1) and (X.T@X)[j,j]==1
    assert abs(entropy(np.eye(d)/sqrt(d),(0,))-7)<1e-12
    print("common",d,b,b/d,"bits",7)


if __name__=="__main__":
    num = 0
    for p in (1/4096,1/1024,1/16,.25,.5,1):
        tag(p)
        num += trace(p)
    print("tag inputs 6, trace tests 180, inside",num)
    common()
    reused(32,7)
    reused(262144,173)
