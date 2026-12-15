"""Two-variable modular rotations at actual retained quantum sends."""

from math import pi, log, sqrt, sin, sinh, cosh, tan, tanh
from itertools import product
from fractions import Fraction
from a_late_cubic_parity_and_an_early_correlated_filter import signs, cubes
import numpy as np

from checking_joint_advice_against_a_fresh_pair_of_masks import dag


def unit(d, rng):
    return np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]


def marginals(rho, delta, dims=(2, 2, 2)):
    a, m, b = dims
    n = a*m*b
    den = ((1-delta)*rho+delta*np.eye(n)/n).reshape(dims+dims)
    AM = np.trace(den, axis1=2, axis2=5)
    MB = np.trace(den, axis1=0, axis2=3)
    A = np.trace(AM, axis1=1, axis2=3)
    B = np.trace(MB, axis1=0, axis2=2)
    return A, AM.reshape(a*m,a*m), MB.reshape(m*b,m*b), B


def power(x,t):
    val, mat = np.linalg.eigh(x)
    assert min(val)>0
    return (mat*np.exp(t*np.log(val)))@dag(mat)


def send(regs, z, back=False):
    A, AM, MB, B = regs
    m = len(AM)//len(A)
    a = np.kron(power(A, 1j*z),np.eye(m))
    b = np.kron(np.eye(m),power(B, 1j*z))
    if not back:
        X = a@power(AM, -1j*z)
        Y = power(MB, -1j*z)@b
        return np.kron(np.eye(len(A)), Y)@np.kron(X, np.eye(len(B)))
    X = power(AM, -1j*z)@a
    Y = b@power(MB, -1j*z)
    return np.kron(X, np.eye(len(B)))@np.kron(np.eye(len(A)), Y)


def H(a):
    e = np.linalg.eigvalsh(a)
    return -sum(x*log(x, 2) for x in e if x>1e-13)


def price(regs):
    A, AM, MB, B = regs
    return (H(AM)+H(MB)-H(A)-H(B))/2


def factors(regs,z,back=False):
    A, AM, MB, B = regs
    a, b = len(A), len(B)
    m = len(AM)//a
    C, D = np.kron(power(A,1j*z),np.eye(m)), np.kron(np.eye(m),power(B,1j*z))
    if not back:
        X = (C@power(AM,-1j*z)).reshape(a,m,a*m)
        Y = (power(MB,-1j*z)@D).reshape(m*b,m,b)
        pieces = [(X[:,s,:],Y[:,s,:]) for s in range(m)]
    else:
        X = (power(AM,-1j*z)@C).reshape(a*m,a,m)
        Y = (D@power(MB,-1j*z)).reshape(m,b,m*b)
        pieces = [(X[:,:,s],Y[s]) for s in range(m)]
    assert np.linalg.norm(sum(np.kron(x,y) for x,y in pieces)-send(regs,z,back)) < 2.e-12
    return pieces


def corners(x,y,gate):
    # In the real direction choose the opposite orientation to the shifted one.
    for i,j in product((0,1),repeat=2):
        a = factors(x, .24+.5j*i)
        b = factors(y,-.37+.5j*j,True)
        terms = [(u@r,v@gate@s) for (u,v),(r,s) in product(b,a)]
        rc = sum(u@dag(u) for u,v in terms), sum(dag(v)@v for u,v in terms)
        cr = sum(dag(u)@u for u,v in terms), sum(v@dag(v) for u,v in terms)
        error = [max(np.linalg.norm(q-np.eye(len(q))) for q in z) for z in (rc,cr)]
        if i+j==1:
            assert error[j] < 1.e-9 and error[i] > .1
        elif not i:
            assert min(error) > .1
        print("oriented squares",i,j,*["%.9g"%z for z in error])


def mult(L,y):
    A = 2*pi*(1+L*L*y*y)/((L/tanh(L)-1)*sin(2*pi*y))
    return 4*log(2)*A*A*tan(pi*y)/pi


def integral(regs,L,back,shift):
    z = np.arange(-336,337)/48.+.5j*shift
    coeff = np.ones(len(z),complex)*L*L/pi
    nz=z!=0
    coeff[nz] = pi*(np.sin(L*z[nz])/np.sinh(pi*z[nz]))**2
    coeff /= (L/tanh(L)-1)*48
    l1 = np.sum(abs(coeff))
    if shift:
        assert l1 < (1+cosh(L))/(L/tanh(L)-1)
    else:
        assert abs(l1-1) < 1e-12
    return sum(q*send(regs,t,back) for q,t in zip(coeff,z))


def contours(x,y,V,rho,derivative):
    for L in (4,8,12):
        F,F1,G,G1 = [integral(regs,L,back,shift) for regs,back in [(x,False),(y,True)]
                     for shift in (0,1)]
        T = G@V@F
        err = max(np.linalg.norm(T-U) for U in (G@V@F1,G1@V@F))
        loss = np.trace((T-V)@rho@dag(T-V)).real
        assert np.linalg.norm(T,ord=2) <= 1+1.e-9
        assert err < 2.e-8 and loss <= derivative*mult(L,1/(sqrt(3)*L))
        print("contour",L,"error %.9g loss %.9g"%(err,loss))


def echo():
    """Alternating GHZ sends. Take the limit before increasing the rounds."""
    den = np.diag([.5]+6*[0.]+[.5])
    assert price(marginals(den,0))==0
    L = 8
    def g(t):
        return t/tanh(t) if t else 1.
    def ft(t):
        return ((g(L+t/2)+g(L-t/2))/2-g(t/2))/(g(L)-1)
    for d in (2.**-10,2.**-22,2.**-40):
        regs = marginals(den,d)
        slope = -2*log(1-d/2)
        for back in (False,True):
            z = .392
            assert np.linalg.norm((send(regs,z,back)-np.eye(8)*np.exp(1j*z*slope))@den)<1.e-13
        losses = [(1-ft(k*slope)**2)**2 for k in (1,1024,2**20)]
        print("echo",d,*["%.9g"%z for z in losses])
        if d > .0001:
            assert losses[-1]>.99
        if d < 1.e-11:
            assert losses[-1]<1.e-24


def first():
    rng = np.random.default_rng(1621)
    kets = unit(6, rng)[:,:2]
    r = np.zeros((8,2),complex)
    r[2:] = kets
    rho = (r*[.7,.3])@dag(r)
    gate = unit(4,rng)
    V = np.kron(np.eye(2),gate)
    post = V@rho@dag(V)
    orig = marginals(rho,0)
    assert np.linalg.matrix_rank(orig[1]) == 3
    A = np.kron(orig[0],np.eye(2))
    assert np.linalg.norm(A@orig[1]-orig[1]@A)>.02
    C = price(orig)+price(marginals(post,0))
    print("two-send target", C)
    for d in (1.e-3, 1.e-5, 1.e-7, 1.e-9):
        x, y = marginals(rho,d),marginals(post,d)
        def W(t,u):
            return send(y,u,True)@V@send(x,t)
        def loss(eta):
            return 1-np.trace(rho@dag(V)@W(1j*eta,1j*eta)).real
        h=1.e-5
        derivative = (loss(h)-loss(-h))/(4*h*log(2))
        norms = [np.linalg.norm(W(.24+.5j*i,-.37+.5j*j),ord=2)
                 for i,j in product((0,1),repeat=2)]
        print("delta",d,"price",derivative,"norms",norms)
        if d==1.e-5:
            corners(x,y,gate)
            contours(x,y,V,rho,derivative)
        assert max(norms) < 1+1.e-7
    assert abs(derivative-C)<1.e-6


def wire_average(regs, L, back, shifted):
    """Actual contour quadrature with independent time per direction."""
    grid = np.arange(-224,225)/32+.5j*shifted
    weights = np.ones(len(grid),complex)*L*L/pi
    nz = grid!=0
    weights[nz] = pi*(np.sin(grid[nz]*L)/np.sinh(pi*grid[nz]))**2
    weights /= 32*(L/tanh(L)-1)

    def turns(x, sign):
        vals, basis = np.linalg.eigh(x)
        assert min(vals)>0
        phases = np.exp(sign*1j*grid[:,None]*np.log(vals)[None,:])
        return (basis*phases[:,None,:])@dag(basis)
    A, AM, MB, B = regs
    d,e = len(A),len(B)
    m = len(AM)//d
    a,b = np.kron(turns(A,1),np.eye(m)), np.kron(np.eye(m),turns(B,1))
    x,y = turns(AM,-1),turns(MB,-1)
    if back:
        # AM on the left receives from MB on the right.
        arr = np.kron(x@a,np.eye(e))@np.kron(np.eye(d),b@y)
    else:
        arr = np.kron(np.eye(d),y@b)@np.kron(a@x,np.eye(e))
    return np.einsum('t,tij->ij',weights,arr)


def direct_cmi(ket,back):
    """Contract the purification with untouched reference at the recipient."""
    x = ket.reshape(2,2,8,-1)
    def s(*sites):
        dims = x.shape
        perm = tuple(sites)+tuple(i for i in range(4) if i not in sites)
        u = x.transpose(perm).reshape(int(np.prod([dims[i] for i in sites])),-1)
        p = np.linalg.svd(u,compute_uv=False)**2
        return -sum(y*log(y,2) for y in p if y>1.e-13)
    recv = 0 if back else 2
    return (s(recv,1)+s(recv,3)-s(recv)-s(recv,1,3))/2


def signed():
    """All 8 masks, including flags rejected by the filter."""
    rng = np.random.default_rng(1618)
    masks = signs(8)[:, cubes(3)]
    gates = [(np.array([unit(2,rng) for _ in range(2)]),
              np.array([unit(4,rng) for _ in range(4)])) for _ in masks]
    Z = np.diag([1.,-1.])
    obs = np.kron(Z,Z)
    ops = []
    for left,right in gates:
        w = np.array([right[x//2]@np.kron(left[x%2],np.eye(2)) for x in range(8)])
        ops.append(dag(w)@obs@w)
    mean = (masks[:,:,None,None]*ops).mean(0)
    v = np.linalg.eigh(mean)[1][:,:,-1]
    rho = .93*(v[:,:,None]*v.conj()[:,None,:])+.07*np.eye(4)/4
    assert max(np.linalg.norm(a@b-b@a) for a,b in product(rho,repeat=2))>.5
    mu = np.array([0.,1.,0.,.25,1.,.5,1.,1.])/4.75
    sigma = np.einsum("x,xij->ij",mu,rho)
    idx = np.array([[16*(x%2)+8*i+2*(x//2)+j for i,j in product(range(2),repeat=2)]
                    for x in range(8)])
    actual = np.zeros((32,32),complex)
    independent = np.zeros_like(actual)
    O = np.zeros_like(actual)
    for x,s in enumerate(idx):
        actual[np.ix_(s,s)] = mu[x]*rho[x]
        independent[np.ix_(s,s)] = mu[x]*sigma
        O[np.ix_(s,s)] = obs

    vals,basis = np.linalg.eigh(actual)
    ket = basis*np.sqrt(np.maximum(vals,0.))
    L = 8.
    delta = 2.**-24
    accurate,approx,cost,entropy,loss,peak = [],[],[],[],[],[]
    for left,right in gates:
        first = np.kron(np.kron(np.diag([1,0]),left[0])+
                        np.kron(np.diag([0,1]),left[1]),np.eye(8))
        second = np.zeros_like(first)
        for x,s in enumerate(idx):
            second[np.ix_(s,s)] = right[x//2]
        W = second@first
        regs = [marginals(U@actual@dag(U),0,(2,2,8)) for U in (first,W)]
        cost.append(sum(price(r) for r in regs))
        for back,U in enumerate([first,W]):
            assert abs(direct_cmi(U@ket,back)-price(regs[back]))<1.e-11
        entropy.append(sum(H(np.trace(r[1].reshape(2,2,2,2),axis1=0,axis2=2))
                           for r in regs))
        F,F1,G,G1 = [wire_average(marginals(U@actual@dag(U),delta,(2,2,8)),L,back,shift)
                     for U,back in [(first,False),(W,True)] for shift in [False,True]]
        T = G@second@F@first
        peak.append(max(np.linalg.norm(T-Z) for Z in (G1@second@F@first,G@second@F1@first)))
        assert peak[-1]<1.e-8 and np.linalg.norm(T,ord=2)<1+1.e-11
        loss.append(np.trace((T-W)@actual@dag(T-W)).real)
        assert loss[-1]<mult(L,1/(sqrt(3)*L))*cost[-1]
        accurate.append(dag(W)@O@W)
        approx.append(dag(T)@O@T)
    blocks = np.array([[op[np.ix_(s,s)] for s in idx] for op in approx])
    Y = (masks[:,:,None,None]*blocks).mean(0)
    pairs = [np.einsum("x,xij,ji", masks[i]*masks[j]*mu,blocks[i]@blocks[j],sigma)
             for i,j in product(range(8),repeat=2)]
    moment = np.einsum("x,xij,ji",mu,Y@Y,sigma)
    assert abs(np.mean(pairs)-moment)<1.e-12 and max(abs(np.imag(pairs)))>.001
    def compress(ops):
        ans = np.zeros_like(O)
        for mask,op in zip(masks,ops):
            for x,s in enumerate(idx):
                ans[np.ix_(s,s)] += mask[x]*op[np.ix_(s,s)]/len(masks)
        return ans
    target = np.trace(actual@compress(accurate)).real
    A = compress(approx)
    observed = np.trace(actual@A).real
    assert abs(np.trace(independent@A@A)-moment)<1.e-12
    assert abs(target-observed) < 2*sqrt(np.mean(loss))
    assert abs(target-.450226254)<1.e-9 and abs(np.mean(entropy)-1.803829077)<1.e-9
    assert 0<np.mean(cost)<np.mean(entropy)
    print("joint flag record","C %.10f S %.10f beta %.10f fitted %.10f moment %.10f"%
          (np.mean(cost),np.mean(entropy),target,observed,moment.real))
    print("mean loss %.10f contour %.10g max ordered imaginary %.10g"%
          (np.mean(loss),max(peak),max(abs(np.imag(pairs)))))


def price_large():
    h = 4097
    r = Fraction(1,h*h)
    beta = Fraction(2*h,1+h*h)
    assert r*(h-13)/2 > Fraction(121,1000000)
    assert r*2**26>3
    chi = r*(h-12+26)
    assert chi < Fraction(245,1000000)
    z = beta/32
    assert z>Fraction(1,2**40) and 2**18*z>3 and 62*z>chi
    lsum = sum(t-185 for t in (min(j,h-j) for j in range(1,h)) if t>=305)
    lower = lsum*(15*beta/16)**2/608
    assert lower>Fraction(11913,10**7) and lower/4096>Fraction(29085,10**11)
    print("4097 sum",lsum,"lower",lower, "conditional %.12g attempt %.12g"%
          (float(lower),float(lower/4096)))


if __name__ == "__main__":
    first()
    echo()
    price_large()
    signed()
