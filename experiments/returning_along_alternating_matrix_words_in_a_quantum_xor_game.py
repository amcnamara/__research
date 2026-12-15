"""Test finite alternating words, including odd skew spans and a long shift.

These small runs force the finite operations. They do not enumerate the
pessimistic sufficient lengths from the dimension-independent theorem.
"""
import numpy as np


def dag(x):
    return np.swapaxes(x.conj(),-1,-2)


def size2(x):
    return np.sum(abs(x)**2).item()


def err(psi,phi,a,b):
    return np.sqrt(size2(a@psi-phi@b.conj())+size2(dag(a)@phi-psi@dag(b.conj())))


def column(x):
    return (dag(x)@x).sum(axis=0)


def positive(x):
    return np.linalg.eigvalsh(x).min()>-2.e-10


def deficits(v):
    i = np.eye(len(v))
    return i-dag(v)@v,i-v@dag(v)


def paths(x,v,L,*,squared=True):
    # The two players build words in the same order. The adjoint
    # intertwiners use the reverse order.
    p,q = deficits(v)
    h = p[None]@p if squared else p[None]
    hits,trace = [],[]
    for _ in range(L):
        a = (x[:,None]@h[None]).reshape(-1,len(v),len(v))
        hits.append(q@q@a if squared else q@a)
        trace.append(size2(h))
        h = dag(v)@a
    assert positive(p-column(np.concatenate(hits))-column(h))
    assert positive(q-column(dag(np.concatenate(hits))))
    return np.concatenate(hits),trace


def clip(x,r=4):
    a,s,b = np.linalg.svd(x)
    return (a*np.minimum(s,r))@b


def score(psi,phi,v,w):
    # M = (|psi><phi|+|phi><psi|)/2. Real overlap makes its trace norm one.
    return .5*(np.vdot(phi,v@psi@w.T)+np.vdot(psi,v@phi@w.T)).real


def finish(psi,phi,v,w):
    def basis(t):
        l,_,r = np.linalg.svd(t)
        u = l@r
        _,a = np.linalg.eigh(u+dag(u)+1.41421356j*(u-dag(u)))
        d = dag(a)@u@a
        assert np.linalg.norm(d-np.diag(d.diagonal()))<1.e-8
        return d.diagonal(),a
    x,a = basis(v)
    y,b = basis(w)
    mass = ((dag(a)@phi@b.conj()).conj()*(dag(a)@psi@b.conj())).real
    assert abs(mass).sum()<=1+1.e-10
    # The two angles are opposite. Scan each constant interval.
    angles = np.angle(np.r_[x,y.conj()])
    cuts = (-angles+np.pi/2)%np.pi
    ends = np.r_[0,np.sort(cuts),np.pi]
    best = -2
    for t in (ends[1:]+ends[:-1])/2:
        u,z = np.sign((x*np.exp(1j*t)).real),np.sign((y*np.exp(-1j*t)).real)
        if u@mass@z>best:
            best = u@mass@z
            U,W = (a*u)@dag(a),(b*z)@dag(b)
    assert abs(score(psi,phi,U,W)-best)<1.e-8
    for op in (U,W):
        assert np.linalg.norm(op@op-np.eye(len(op)))<1.e-8
    return best


def skew(d,theta,rng):
    # Two signed sectors of size d, one extra dimension on Bob's side.
    s = 2*d
    j = np.eye(s+1)[:s]
    psi = j/np.sqrt(s)
    phi = np.diag(np.repeat([1.,-1.],d))@psi
    phase = np.ones(s+1,complex)
    phase[d-1:s:d] = np.exp(1j*theta)
    partner = np.diag(np.r_[np.repeat([1.,-1.],d),0])
    x = np.zeros((d+1,s,s))
    for i in range(d):
        a = np.zeros((d,d))
        a[i,(i+1)%d] = 1
        x[i] = np.kron(np.eye(2),a-a.T)/np.sqrt(2)
    y = np.diag(phase)@partner@dag(j)@x@j
    y[-1,-1,-1] = 1
    v = np.kron(np.eye(2),np.diag([1.]*(d-1)+[0]))
    w = partner@dag(j)@v@j

    def basis(n):
        return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
    a,b = basis(s),basis(s+1)
    x,v = a@x@dag(a),a@v@dag(a)
    y,w = b@y@dag(b),b@w@dag(b)
    psi,phi = a@psi@b.T,a@phi@b.T
    for l in (x,y):
        for g in (column(l),column(dag(l))):
            assert np.linalg.norm(g-np.eye(len(g)))<1.e-10
    first = np.tensordot(rng.normal(size=len(x))+1j*rng.normal(size=len(x)),x,1)
    assert np.linalg.matrix_rank(first)==s-2
    value = sum(score(psi,phi,u,z) for u,z in zip(x,y))
    e = err(psi,phi,x,y)
    assert abs(e**2-4*(1-value))<1.e-10

    # Since the unmatched projections are exact, P²=P and Q²=Q.
    left,_ = paths(x,v,2)
    right,_ = paths(y,w,2)
    assert size2(left[:len(x)])<1.e-16
    assert abs(size2(left@psi)-.5/d)<1.e-10
    assert err(psi,phi,left,right)<=2*np.sqrt(2)*e+1.e-10
    good = 0
    for _ in range(24):
        signs = rng.choice([-1,1],len(left))
        m,n = np.tensordot(signs,left,1),np.tensordot(signs,right,1)
        good += int(size2(m@psi)>.1/d)
        assert err(psi,phi,clip(m),clip(n))<=err(psi,phi,m,n)+1.e-10
    assert good
    # Force clipping by coherently signing 64 scaled copies of every word.
    m,n = -8*left.sum(axis=0),-8*right.sum(axis=0)
    assert np.linalg.norm(m,2)>7
    assert err(psi,phi,clip(m),clip(n))<=err(psi,phi,m,n)+1.e-10

    def step(t,z):
        p,q = deficits(t)
        t = t+q@clip(z)@p/12
        for _ in range(10):
            assert positive(deficits(t)[0])
            t = t+t@deficits(t)[0]/2
        return t
    v,w = step(v,m),step(w,n)
    assert size2(v@psi)>1-1.e-9
    real = finish(psi,phi,v,w)
    assert real>.95
    print("skew",d,theta,good,round(value,8),round(err(psi,phi,v,w),8),round(real,8))


def shift(d):
    # No hit before d, even though the initial pair agrees exactly.
    v = np.eye(d,k=-1)
    x = np.eye(d)[None]
    w,t = paths(x,v,d)
    assert np.allclose(t,1)
    assert size2(w[:-1])==0 and size2(w[-1])==1
    assert np.linalg.norm(column(w)+dag(v)@v-np.eye(d))==0
    print("shift",d,"first hit",len(t))


def nonprojective(rng):
    """Check the soft deficits on nonscalar full-rank Schmidt weights."""
    d = 5

    def random_unitary():
        return np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]

    # X is a bistochastic tuple. W is close to, but not exactly, the
    # opposite adjoint partner. Each step retains the actual two states.
    x = np.array([random_unitary(),random_unitary()])/np.sqrt(2)
    L = 6
    h = random_unitary()
    s = np.array([.0002,.997,.999,.024,.998])
    v = (random_unitary()*s)@random_unitary()
    p,q = deficits(v)
    left,traces = paths(x,v,L)
    basic,_ = paths(x,v,L,squared=False)
    assert np.max(abs(q@basic@p-left))<1.e-10
    assert sum(traces)<=d+1.e-10
    slack = p-p@p
    assert np.linalg.norm(slack)>1.e-3
    for noise in (0.,1.e-5,.01):
        psi = np.diag(1+np.arange(d)*noise)
        psi = psi/np.linalg.norm(psi)
        phi = h@psi
        phase = np.exp(1j*np.arange(d)*noise)
        y = (phase[:,None]*h.T)@x.conj()
        w = (phase[:,None]*h.T)@v.conj()
        # On a maximally entangled input psi=I/sqrt(d) the partner
        # Y satisfies H conjugate(Y)=X.
        a = np.vdot(psi,slack@psi).real
        b = np.vdot(phi,(q-q@q)@phi).real
        delta = err(psi,phi,v,w)
        assert abs(a-b)<2*delta+1.e-10
        eps = delta+err(psi,phi,x,y)
        right,_ = paths(y,w,L)
        assert err(psi,phi,left,right)<(2*L+8)*np.sqrt(L)*eps+1.e-10
        norm = np.vdot(psi,p@psi).real
        sigma = (2*L+8)*np.sqrt(L)*eps
        lo = norm-3*a-(1+sigma)**2/L-(np.sqrt(3*b)+sigma)**2
        assert size2(left@psi)>=lo-1.e-10
        signs = rng.choice([-1,1],len(left))
        z = np.tensordot(signs,basic,1)
        t = p@psi
        incr = q@clip(z)@p/12
        for sign in (1,-1):
            assert positive(deficits(v+sign*incr)[0])
        assert size2(t)<=norm+1.e-10
        print("soft",noise,round(float(delta),9),round(size2(left@psi),9))


if __name__ == "__main__":
    rng = np.random.default_rng(1690)
    for d in (3,5,9,17):
        for theta in (0.,.04):
            skew(d,theta,rng)
    for d in (2,7,31,65):
        shift(d)
    nonprojective(rng)
