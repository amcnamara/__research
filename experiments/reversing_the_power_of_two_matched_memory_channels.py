"""Two placements of a wire at maximal correlation one. Finite numerical checks."""
from math import ceil, sqrt
import numpy as np
from one_flag_at_the_maximal_correlation_of_two_memories import coefficients, power, price, marginal

I = np.eye(2)
X = I[::-1]
Z = np.diag([1., -1.])


def ket(u):
    return np.outer(u,u.conj())


def products(c):
    z, w = I[0], np.array([c,1.])/sqrt(1+c*c)
    return (ket(np.kron(z,z)) + ket(np.kron(w,w)))/2


def form(matrix):
    return np.kron(matrix,I)-np.kron(I,matrix)


def matched_kernel(rho):
    R = power(rho,.5)
    left, right = [], []
    for e in np.eye(4).reshape(4,2,2):
        left.append((np.kron(e,I)@R).ravel())
        right.append((-np.kron(I,e)@R).ravel())
    _,s,Vh = np.linalg.svd(np.array(left+right).T)
    r = (s>1.e-9).sum()
    return Vh[r:].conj().T, s[r-1]


def certificate(c):
    rho = products(c)
    assert abs(coefficients(rho,2)[1]-1) < 1.e-9
    P = np.array([[1.,-2*c],[0.,-1.]])
    assert np.linalg.norm(form(P)@rho) < 1.e-12
    H = -(X+c*Z)/(2*c*(1+c*c))
    tau = np.kron(*marginal(rho,2))
    assert abs(np.trace(form(P).T@form(P)@tau)-2)<1.e-12
    V,sigma = matched_kernel(rho)
    assert V.shape==(8,2)
    # The dual functional annihilates all matched columns, and equals the
    # independent square norm as a quadratic form on this whole subspace.
    for u in V.T:
        A,B = u.reshape(2,2,2)
        assert np.linalg.norm(A-B)<1.e-8 and abs(np.trace(H@A))<1.e-7
        for v in V.T:
            C,D = v.reshape(2,2,2)
            lhs = np.trace(H@A.conj().T@C)
            rhs = np.trace(form(A).conj().T@form(C)@tau)
            assert abs(lhs-rhs)<1.e-7
    raw, independent = price(rho,P,P,.001)
    assert abs(c*independent/sqrt(raw)-sqrt(2)) < .0001
    e,d = price(rho,(I-Z)/2,(I-Z)/2,1)
    print("product",c,"sigma",sigma,"dual cost",sum(abs(np.linalg.eigvalsh(H))),
          "small ratio",independent/sqrt(raw),"copy",e,d)


def physical_placements(c,t,r,seed):
    """The priors are different entangled states on r by r systems."""
    rng = np.random.default_rng(seed)
    rho = products(c)
    tau = np.kron(*marginal(rho,2))
    P = np.array([[1.,-2*c],[0.,-1.]])
    L = np.array([power(I-t*t*P.T@P,.5),t*P])
    def draw():
        return rng.standard_normal((r,r))+1j*rng.standard_normal((r,r))
    eta = draw()
    eta /= np.linalg.norm(eta)
    omega = eta + .25*t*t*draw()/r
    omega /= np.linalg.norm(omega)
    # Flatten the two shared outputs into the first and last data systems.
    W = np.einsum("mai,bj,xy->axmbyij",L,I,eta).reshape(-1,4)
    Y = np.einsum("ai,mbj,xy->axmbyij",I,L,omega).reshape(-1,4)
    for F in (W,Y):
        assert np.linalg.norm(F.conj().T@F-np.eye(4)) < 1.e-12
    diff = (W-Y).conj().T@(W-Y)
    e = sqrt(np.trace(diff@rho).real)
    d = np.trace(diff@tau).real
    # Common contractions, then project all 2r² pairs to the matched kernel.
    col = np.einsum("mij,axy->mxyaij",L,np.array([eta,omega])).reshape(-1,8).T
    a,b = [col.T.reshape(-1,2,2,2)[:,k] for k in (0,1)]
    cross = np.einsum('kai,kbj->ijab',a.conj(),b).transpose(0,3,2,1).reshape(4,4)
    assert np.linalg.norm(cross-W.conj().T@Y) < 1.e-11
    V,sigma = matched_kernel(rho)
    U = V@(V.conj().T@col)
    assert np.linalg.norm(U-col) <= e/sigma+1.e-11
    A = U.T.reshape(-1,2,2,2)[:,0]
    delta = np.linalg.norm(sum(a.conj().T@a for a in A)-I,2)
    assert delta<=2*e/sigma+(e/sigma)**2+1.e-11
    M = 1/(c*sqrt(1+c*c))
    assert sqrt(d) <= sqrt(M*delta)+sqrt(2)*e/sigma+1.e-11
    return d/e


def reverse():
    # Matching on one entangled ray sends each matrix to its transpose.
    psi = I.reshape(-1)/sqrt(2)
    L = np.array([X,Z])/sqrt(2)
    scores = [0.,0.]
    for A in L:
        for B in L:
            for k,R in enumerate((B.T@A.T,A.T@B.T)):
                scores[k] += np.linalg.norm((np.kron(A@B,I)-np.kron(I,R))@psi)**2
    assert scores[0] < 1.e-24 and abs(scores[1]-2)<1.e-12
    print("products reversed and same order",scores)
    # A full-rank nonuniform Schmidt vector. Pairing need not preserve *.
    D = np.diag([sqrt(.75),.5])
    Y = lambda P: D@P.T@np.linalg.inv(D)
    assert np.linalg.norm(Y(X).T-Y(X))>1
    assert np.allclose(Y((I+Z)/2),(I+Z)/2)
    for P in (X,Z,X@Z):
        assert np.linalg.norm((np.kron(P,I)-np.kron(I,Y(P)))@D.ravel())<1.e-12


def powers(t):
    # Id+t² Pi is the channel with matched Kraus column (I,tP).
    P = np.array([[1.,-2.],[0.,-1.]])
    op = np.eye(4)+t*t*np.kron(P,P)
    h = np.linalg.norm(op-np.eye(4),2)
    n = ceil(.125/h)
    assert .125<=n*h<=.25
    G = np.linalg.matrix_power(op,n)
    dist = np.linalg.norm(G-np.eye(4),2)
    defect = np.linalg.norm((G.T@I.ravel()).reshape(2,2)-I,2)
    assert dist>=1/16 and defect>.09
    print("powers",t,n,"superoperator change",dist,"trace defect",defect)


if __name__=="__main__":
    for c in (1.,.2,.01,.001):
        certificate(c)
    assert price(products(0),(I-Z)/2,(I-Z)/2,1)==(0.,1.)
    print("exact common bit",price(products(0),(I-Z)/2,(I-Z)/2,1))
    for c in (1.,.2,.05):
        z = [physical_placements(c,t,r,i) for t in (.1,.01,.001)
             for r in (2,3,11,31) for i in range(5)]
        print("independent priors",c,len(z),min(z),max(z))
    reverse()
    for t in (.1,.01,.001,.0001,.00001):
        powers(t)
