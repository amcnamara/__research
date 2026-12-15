"""Independent three-send contour check with a full reference.

Only import the fixed physical matrices. The local marginals, matrix
exponentials and quadrature are rebuilt here.
"""
import numpy as np
from checking_the_two_strip_identity_with_a_singular_receiver import fixture


def adj(u):
    return u.conj().swapaxes(-2,-1)


def spectral(psi,gates,reg):
    # Always use the physical ordering A M B. An odd transfer interchanges
    # the two send/receive labels and the order of the two local cocycles.
    steps = []
    C,D = 0.,0.
    for send, gate in enumerate(gates):
        local = []
        for count in (1,2,-2,-1):
            right = count<0
            k = abs(count)
            z = psi.reshape(2,2,2,-1)
            if right:
                z = np.moveaxis(z,3,0).reshape(-1,2**k).T
            z = z.reshape(2**k,-1)
            r,u = np.linalg.eigh(z@adj(z))
            r = np.maximum(0.,r)
            h = np.log((1-reg)*r+reg/len(r))
            sign = 1 if k==1 else -1
            D += sign*(r@h)
            C += sign*(r@np.log2(np.maximum(1.e-300,r)))/2
            eye = np.eye(2**(3-k))
            U = np.kron(eye,u) if right else np.kron(u,eye)
            freq = np.tile(h,len(eye)) if right else np.repeat(h,len(eye))
            local.append((U,sign*freq))
        order = (2,3,0,1) if send%2 else (1,0,3,2)
        steps.append((gate,[local[i] for i in order]))
        psi = gate@psi
    return psi,C,D,steps


def contour(records,side,resolution,L=2.,reverse=False):
    # Uniform trapezoids at both ends of the real axis, then composite
    # Simpson weights on the full compact cosine support.
    real = np.arange(-(L+4)*resolution,(L+4)*resolution+1)/resolution
    z = real+.25j*side
    u = np.arange(-L*resolution,L*resolution+1)/resolution
    a = np.ones(len(u))
    a[1:-1:2] = 4
    a[2:-1:2] = 2
    h = np.exp(-4*(z[:,None]-u)**2)@(a*np.cos(np.pi*u/(2*L)))
    w = (2*h/(3*resolution*np.sqrt(np.pi)))**2/(L*resolution)
    out = np.eye(8)
    for i,(gate,local) in enumerate(records):
        t = .25j+(-1)**i*z
        if i==1 and reverse:
            t = t.real+1j*(.25+z.imag)
        for U,f in local:
            out = U@(np.exp(1j*t[:,None,None]*f[None,:,None])*(adj(U)@out))
        out = gate@out
    contract = lambda y: np.einsum("t,tij->ij",y,out)
    # Compare both sides of the Harnack estimate on the unshifted line.
    return contract(w),contract(w.conj()),sum(abs(w)),out[len(z)//2],real,w,out


def direct(exponent,reg):
    psi,gates = fixture()
    psi[:,1] *= 2.**(-exponent)
    psi /= np.linalg.norm(psi)
    final,c,d,records = spectral(psi,gates,reg)
    values = []
    for y in (0,1,-1):
        a,b,w,m,t,bins,maps = contour(records,y,128)
        x = contour(records,y,64)[0]
        fine = (16*a-x)/15
        assert w < 1
        if y==0:
            center = fine
            mid = 1-np.vdot(final,m@psi).real
            assert 0<=mid<=d/np.pi+1.e-10
            f = 1-np.einsum('ki,tkj,ji->t',final.conj(),maps,psi).real
            pair = (f+f[::-1])*.5
            ratio = pair/np.cosh(2*np.pi*t)
            assert ratio.min()>-1.e-11 and ratio.max()<=mid+1.e-10
            assert b.shape==(8,8)
            assert (bins@np.cosh(2*np.pi*t)).real < (
                np.exp(np.pi**2/4)*np.sinh(4*np.pi)/(4*np.pi*17))
        values.append((np.linalg.norm(fine-center,2),np.linalg.norm(b-center,2)))
    gap = max(g for g,_ in values)
    bad = min(b for _,b in values[1:])
    assert gap<2.e-9 and bad>.001
    shift = np.linalg.norm(contour(records,1,128,reverse=True)[0]-center,2)
    assert shift>.01
    print("opposite",exponent,round(c,11),round(d,11),round(mid,11),
          "%.2e"%gap,round(bad,8),round(shift,8))


def entropy(psi,which):
    axes = tuple(which)+tuple(i for i in range(psi.ndim) if i not in which)
    u = psi.transpose(axes).reshape(np.prod([psi.shape[i] for i in which]),-1)
    s = np.linalg.svd(u,compute_uv=False)**2
    s = s[s>1.e-13]
    return -s@np.log2(s)


def charge(psi):
    h = lambda *a: entropy(psi,a)
    # A flag, message, B flag, full reference
    return .5*(h(1,2)+h(2,3)-h(2)-h(1,2,3))


def controlled(k,p,rng):
    # Subspaces of size k and k+1 at the respective flags. Keep both
    # the reference and the joint label catalyst until the last inner product.
    d = k+1
    ranks = (k,d)
    w = (1-p,p)
    def rotation(n):
        return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
    U = [rotation(d) for _ in ranks]
    pairs = list(np.ndindex(*ranks))
    tags = len(pairs)

    # The map on each side is an isometry with the tag and both local
    # label indices unchanged. Unused Alice output is required to be zero.
    def lift(z):
        got = np.zeros((2,d,d,2,2*d,tags),complex)
        target = np.zeros_like(got)
        for label,choice in enumerate(pairs):
            for t,i in enumerate(choice):
                left = np.roll(adj(U[t])@z[t,:,t,:],-i,axis=0)
                right = U[t][:,i]
                got[t,:,:,t,:,label] = np.einsum("ir,j->ijr",left,right)
                target[t,0,:,t,:,label] = z[t,:,t,:]
        # Matching catalyst labels are a subspace with basis |l,l>.
        got /= np.sqrt(tags)
        target /= np.sqrt(tags)
        assert abs(np.linalg.norm(got)-1)<1.e-11
        assert abs(np.linalg.norm(target)-1)<1.e-11
        err = np.linalg.norm(got-target)**2
        assert abs(err-2*sum(a*(1-1/r) for a,r in zip(w,ranks)))<1.e-10
        return err

    c = 0
    for mode in ("pure","partial","mixed"):
        psi = np.zeros((2,d,2,2*d),complex)
        basis = rotation(2*d)
        for t,r in enumerate(ranks):
            ref = basis[t*d:t*d+r]
            if mode=="pure":
                ref = np.repeat(basis[0:1],r,axis=0)
            elif mode=="partial":
                ref = basis[:r]
            psi[t,:,t,:] = np.sqrt(w[t]/r)*(U[t][:,:r]@ref)
        price = charge(psi)
        target = sum(a*np.log2(b) for a,b in zip(w,ranks))
        assert abs(price-(0. if mode=="pure" else target))<1.e-10
        rho = psi.reshape(-1,2*d)@adj(psi.reshape(-1,2*d))
        cross = np.linalg.norm(rho[:2*d,2*d:])
        if mode=="mixed":
            assert cross<1.e-10
        elif 0<p<1:
            assert cross>1.e-3
        c = max(c,price)
        err = lift(psi)
    print("copy",k,p,tags,round(c,8),round(err,8))


def transfer_svd(d,rng):
    # Directly contract the returned resource in an unflagged transfer.
    # A fixed label state has Schmidt probabilities p; random local
    # isometries mix the labels, including null values.
    def isometry(n,m):
        return np.linalg.qr(rng.normal(size=(n,m))+1j*rng.normal(size=(n,m)))[0]
    for r in (1,3,6):
        p = np.arange(1,r+1,dtype=float)**2
        p /= p.sum()
        A = isometry(d*r,d*r).reshape(d,r,d,r)[0]
        B = isometry(d*r,r).reshape(d,r,r)
        D = np.einsum('a,b,aib,jab->ji',np.sqrt(p),np.sqrt(p),A,B)
        assert np.linalg.norm(D,ord='nuc')<=1+1.e-10
    # Individual basis maps and the balanced common map.
    eye = np.eye(d)
    common = sum(np.outer(x,x) for x in eye)/d
    assert np.linalg.norm(common,ord="nuc")<=1+1.e-10
    print("basis",d,1.,round(common.diagonal().min(),8))


if __name__ == "__main__":
    direct(0,1.e-3)
    direct(13,1.e-9)
    rng = np.random.default_rng(1696)
    for d in (2,3,7):
        transfer_svd(d,rng)
    for k in (1,2,5):
        for p in (0.,.002,.375,1.):
            controlled(k,p,rng)
