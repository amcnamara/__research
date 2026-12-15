"""A nonuniform entangled pair and two disjoint local summands, with reference."""
from math import pi, sin, sqrt
import numpy as np

ETA = np.array([[2,0],[0,1j]],complex)/sqrt(5)


def prepend_spares(psi,n):
    for _ in range(n-1):
        psi = psi[...,None,None]*ETA
    return psi


def shift(v,j,who,axes):
    perm = list(range(v.ndim))
    for i,a in enumerate(axes):
        perm[a+who] = axes[(i-j)%len(axes)]+who
    return v.transpose(perm)


def reflect(psi,which,N):
    # Positions: reference, computational bit, local summand flags, primary
    # pair, then previously used pairs. Prepare N-1 more. Compute the two
    # flags by local controls and uncompute them unchanged.
    start = psi.ndim
    full = prepend_spares(psi,N)
    axes = [4]+list(range(start,full.ndim,2))
    vec = full[:,:,which,which]
    axes = [i-2 for i in axes]
    # Work in the index blocks, leaving the common 1/sqrt(N) implicit.
    branches = [shift(shift(vec,j,0,axes),j,1,axes) for j in range(N)]
    average = sum(branches)/N
    back = [shift(shift(v-2*average,-j,1,axes),-j,0,axes)
            for j,v in enumerate(branches)]
    # Equal final blocks are exactly the initial uniform index state.
    assert max(np.max(abs(v-back[0])) for v in back)<2e-13
    full[:,:,which,which] = back[0]
    return full


def projected(psi,which,noise=0.):
    out = psi.copy()
    v = psi[:,:,which,which]
    good = np.einsum("ij,abij...->ab...",ETA.conj(),v)
    same = np.einsum("ab...,ij->abij...",good,ETA)
    out[:,:,which,which] = v-2*same-noise*(v-same)
    return out


def unitary(m,sv):
    b = .9
    theta = pi/(2*m)
    anc = np.array([1,1j])
    mean = (.8+.2j)
    x = sin(theta)*sv[:,None]*anc[None,:]/(b*mean)
    n = np.sqrt(1-abs(x)**2)
    A = np.empty((2,2,2,2),complex)
    A[:,0,0,:] = A[:,1,1,:] = n
    A[:,1,0,:] = x
    A[:,0,1,:] = -x.conj()
    B = np.array([[sqrt(1-b*b),-b],[b,sqrt(1-b*b)]])
    def run(v,reverse=False):
        X,Y = (A.conj().swapaxes(1,2), B.T) if reverse else (A,B)
        return np.einsum("dija,kl,rdjlab...->rdikab...",X,Y,v)
    return run


def full(m,N,low):
    sv = np.array([.999,low])
    run = unitary(m,sv)
    # Two nonparallel reference vectors, hence not diagonal in the SVD basis.
    state = np.array([[4,1j],[1,1]],complex)/sqrt(19)
    seed = np.zeros((2,)*6,complex)
    seed[:,:,0,0] = state[:,:,None,None]*ETA
    true = ideal = clean = run(seed)
    assert np.max(abs(run(ideal,True)-seed))<1e-12
    def block(v):
        return np.einsum("ab,rdab->rd",ETA.conj(),v[:,:,1,1])
    assert np.max(abs(block(ideal)-state*sv*sin(pi/(2*m))))<1e-12
    for _ in range((m-1)//2):
        def step(v,refl):
            return -run(refl(run(refl(v,1),True),0))
        true = step(true,lambda v,k: reflect(v,k,N))
        ideal = step(ideal,projected)
        clean = step(clean,lambda v,k: projected(v,k,2/N))
    want = np.sin(m*np.arcsin(sv*sin(pi/(2*m))))
    assert np.max(abs(block(ideal)-state*want))<1e-12
    padded = prepend_spares(ideal,1+(N-1)*(m-1))
    inner = np.vdot(ideal,clean)
    assert abs(np.vdot(padded,true)-inner)<1e-11
    assert abs(np.vdot(true,true)-1)<1e-11
    err = np.linalg.norm((padded-true).reshape(-1))
    assert err<=2*sqrt((m-1)/N)
    print(m,N,low,"full %.8f leaked square %.8f"%(err,1-np.vdot(clean,clean).real))



def reuse():
    # The first pair has a bit error on Alice. Eta is even, its bit error odd.
    N,t = 8,4
    starts = list(range(0,2*N,2))
    v = prepend_spares(ETA[::-1,:],N)
    w = v.copy()
    for h in range(t):
        prefixes = [shift(shift(w,k,0,starts),k,1,starts) for k in range(N)]
        avg = sum(prefixes)/N
        w = w-2*avg
        # The sign operation and inverse shifts return exactly the same
        # altered state at every control value.
        assert all(np.max(abs(w-shift(shift(p-2*avg,-k,1,starts),-k,0,starts)))<1e-12
                   for k,p in enumerate(prefixes))
        # A product unitary between reflections, minus Z times Z at site 0.
        w[0,0] *= -1
        w[1,1] *= -1
    err = np.linalg.norm((v-w).ravel())
    assert abs(err-2*abs(sin(t*np.arcsin(1/sqrt(N)))))<1e-12
    assert err>2*sqrt(t/N)
    print("reuse N=8 four calls %.8f vs fresh bound %.8f"%(err,2*sqrt(t/N)))


def completions():
    # Two contractions agree exactly on the incoming ket. Their common
    # lower-right dilation prescription need not give the same sine polynomial.
    e = np.eye(2)[:,0]
    results = []
    for S in (np.array([[.9,0],[0,0]]),np.array([[.9,.3],[0,.1]])):
        assert np.allclose(S@e,.9*e) and np.linalg.norm(S,2)<=1
        def root(H):
            val,V = np.linalg.eigh(H)
            return (V*np.sqrt(val))@V.T
        X = S/2
        U = np.block([[root(np.eye(2)-X.T@X),-X.T],
                      [X,root(np.eye(2)-X@X.T)]])
        p,q = np.diag([1,1,0,0]),np.diag([0,0,1,1])
        V = -U@(np.eye(4)-2*p)@U.T@(np.eye(4)-2*q)@U[:,:2]
        block = V[2:,:]@e
        assert np.allclose(block,1.5*S@e-.5*S@S.T@S@e)
        diff = V-np.vstack((np.zeros((2,2)),S))
        assert min(np.linalg.eigvalsh(np.eye(2)-S.T@S-diff.T@diff))>-1e-13
        results.append(block)
    assert np.linalg.norm(results[0]-results[1])>.04
    print("equal input block, distinct amplified outputs",results[0],results[1])


def larger():
    # Retain the clean compression, hence the full norm via overlap, at
    # parameters above the generic length and precision thresholds.
    eps = .125
    m = 173
    N = 1 << int(np.ceil(np.log2(16*(m-1)/eps**2)))
    assert m-2<pi*np.exp(4)<m and 2*sqrt((m-1)/N)<=eps/2
    sv = np.array([1.,.001])
    run = unitary(m,sv)
    seed = np.zeros((2,)*6,complex)
    seed[:,:,0,0] = np.diag(np.sqrt([1-1e-5,1e-5]))[:,:,None,None]*ETA
    goal = np.zeros_like(seed)
    goal[:,:,1,1] = seed[:,:,0,0]
    clean = run(seed)
    ideal = clean.copy()
    def step(v,e):
        return -run(projected(run(projected(v,1,e),True),0,e))
    for _ in range((m-1)//2):
        clean = step(clean,2/N)
        ideal = step(ideal,0)
    err = sqrt(2-2*np.vdot(ideal,clean).real)
    assert err<2*sqrt((m-1)/N)
    assert np.linalg.norm(ideal-goal)<eps/2
    assert sqrt(2-2*np.vdot(goal,clean).real)<eps
    old = 1 << int(np.ceil(np.log2((4*(m-1)/eps)**2)))
    def price(n):
        return 2*(m-1)*n.bit_length()
    print("m=173 full %.8f new"%(err,),N,price(N),"previous",old,price(old))


if __name__=="__main__":
    reuse()
    completions()
    larger()
    for low in (0,.03):
        for m,N in ((3,4),(5,2)):
            full(m,N,low)
