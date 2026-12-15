"""Test a changing wire on a vacuum and Bell mixture, including every spectator."""
from functools import lru_cache
from itertools import product
from math import sqrt
import numpy as np
from where_the_first_purified_memory_copy_changes import power, stack, local, alpha

eps = 2.e-9
A = np.array([[0., 2.], [0., 0.]])
eye = np.eye(2)
L = A / sqrt(3)
base = np.array([eye, A, A.T / sqrt(3), np.diag([-1/sqrt(3), sqrt(3)])])
row = np.array([1., 3., 1/3, 1.])
corr = np.array([1., 1., 1/3, -1/3])
bell = np.array([0., .5, .5, 0.])
rho = np.diag([.5, 0., 0., 0.]) + np.outer(bell, bell)


def norm2(z):
    return np.vdot(z, z).real


@lru_cache(None)
def basis(n):
    a = stack([np.diag([.75, .25])] * n).diagonal()
    names = np.array(list(product(range(4), repeat=n)), dtype=int)
    E = np.array([stack(base[z]) for z in names])
    vec = E * np.sqrt(a)
    g = np.prod(row[names], axis=1)
    c = np.prod(corr[names], axis=1)
    return a, names, vec, g, c


def marginal_expansion(T, n):
    a, _, vec, _, _ = basis(n)
    return np.einsum("zxy,xhsyi,y->zhsi", vec.conj(), T, np.sqrt(a), optimize=True)


def programs(n, mode):
    d = 2**n
    G = [local(n, A, j) for j in range(n)]
    if mode == "joint":
        hits = [stack([A]*n)/2**(n+2)]
    elif mode == "growing":
        hits = [sqrt(alpha/n)*x for x in G]
    else:
        hits = [sum(G)/(4*sqrt(n))]
    C = np.stack([power(np.eye(d)-sum(x.T@x for x in hits), .5)] + hits, axis=1)
    if mode not in ("skew", "loss"):
        return (C[:, :, None, :, None], np.ones(1)), (C[:, :, None, :, None], np.ones(1))
    gen = np.random.default_rng(401+n)
    a = np.array([.999, .001])
    b = np.array([.999, .0001, .0009])

    def skew(r, s):
        V = np.einsum("xhj,si->xhsji", C, np.eye(s, r)).reshape(2*d*s, -1)
        if r > s:
            selected = np.arange(r*d) % r < s
            V[:, ~selected] = np.linalg.qr(V[:, selected], mode="complete")[0][:, d*s:d*r]
        noise = gen.normal(size=(r*d, r*d)) + 1j*gen.normal(size=(r*d, r*d))
        eig, U = np.linalg.eigh(noise + noise.conj().T)
        V = V @ ((U * np.exp(.001j*eig)) @ U.conj().T)
        assert np.linalg.norm(V.conj().T @ V - np.eye(r*d)) < eps
        if mode == "loss":
            V[1::4] *= .7
        return V.reshape(d, 2, s, d, r)
    return (skew(2, 3), a), (skew(3, 2), b)


def test_live(T, prior, out, n, J, C, true):
    t, m = len(J), T.shape[1]
    D = 2**t
    other = [j for j in range(n) if j not in J]
    a0 = basis(n-t)[0]
    alpha0, beta0 = np.kron(a0, prior), np.kron(a0, out)
    r, s = len(alpha0), len(beta0)
    perm = [*J, n, *other, n+1, *(n+2+j for j in J+other), 2*n+2]
    V = T.reshape((2,)*n + T.shape[1:3] + (2,)*n + (len(prior),))
    V = V.transpose(perm).reshape(D, m, s, D, r)
    a, words, vec, _, lam = basis(t)
    F = marginal_expansion(V, t).reshape(4**t, m*s, r)
    singles = 4**np.arange(t-1, -1, -1)
    B = F[singles].conj()
    K = B.reshape(-1, r).conj().T @ B.reshape(-1, r)
    assert np.linalg.norm(K, 2) <= 1+eps
    assert np.linalg.norm(sum(X@X.conj().T for X in B), 2) <= 1/3+eps
    test = sum(np.kron(local(t,L,j), X) for j,X in enumerate(B))
    Xi = (V*np.sqrt(a[:,None]*alpha0)).reshape(D*m*s, D*r)
    assert norm2(Xi@test.T) <= np.dot(alpha0, K.diagonal().real)/3+eps
    assert 1-norm2(Xi) <= true+eps
    # All live cutoffs, including ones below the theoretical choice.
    for k in range(1, t+1):
        keep = (lam==1) & (words.sum(1)<=k)
        short = F*np.sqrt(alpha0)*keep[:,None,None]
        th = np.einsum("zxy,zoi->xoyi", vec, short, optimize=True).reshape(Xi.shape)
        delta = sqrt(norm2(Xi-th))
        tested = norm2(th@test.T)
        back = (th@test.T)@test.conj()
        assert sqrt(norm2(back)) <= 4*(k+2)*4/3 + eps
        baseline = norm2(th.reshape(-1,r)@power(K,.5).T)/3
        gain = 0.
        for z in np.flatnonzero(keep):
            possible = [j for j in range(t) if not words[z,j]]
            if possible:
                y = sum(short[z+singles[j]]@B[j].T for j in possible)
                gain += norm2(y)
                if z == 0:
                    vac = np.tile(np.sqrt(beta0),m)@y.diagonal()
                    assert abs(vac.imag) < eps and vac.real**2 <= m*norm2(y)+eps
        assert abs(tested-baseline-gain) < eps
        assert gain <= 2*sqrt(norm2(back))*delta+(true+2*delta)/3+eps
        moment = np.einsum('zoi,z->', abs(short)**2, (words.sum(1)+2)**2)
        assert moment <= 2.5*(k+2)**2*true + 12*sqrt(m) + eps
        assert norm2(back) <= (16/3)**2 * 5 * moment + eps
    _, all_words, _, _, _ = basis(n)
    valid = (all_words[:,J].max(1)<=1) & (all_words[:,J].sum(1)==1)
    reward = np.sqrt(row[all_words[:,other]].prod(1))
    price = np.einsum("zhsr,s,r,z->",abs(C)**2,np.sqrt(out),np.sqrt(prior),valid*reward)
    assert abs(price-vac)<eps
    return price


def side(T, prior, out, n, C, true):
    _, labels, _, g, lam = basis(n)
    m = T.shape[1]
    assert np.einsum("zhsr,s,z->",abs(C)**2,out,g) <= m+eps
    expectation = 0.
    for live in product([0,1], repeat=n):
        J = [i for i,b in enumerate(live) if b]
        if J:
            amount = test_live(T, prior, out, n, J, C, true)
            expectation += amount*(1/3)**len(J)*(2/3)**(n-len(J))
    keep = (lam == 1) & (labels.sum(1)>0)
    mass = np.einsum("zhsr,s,r->", abs(C[keep])**2, np.sqrt(out), np.sqrt(prior))
    assert mass <= 3*expectation+eps
    return expectation


def direct(T, U, x, y, n):
    # Full, entangled physical state in left/right order. No support projection.
    d = 2**n
    order = [i+2*j for start in (0,2*n) for i in (start,start+1) for j in range(n)]
    R = stack([rho]*n).reshape([2]*(4*n)).transpose(order).reshape(d*d,d*d)
    joint = np.einsum("xhsyr,thrws,r,s->ytxw", T.conj(), U, np.sqrt(x), np.sqrt(y),
                      optimize=True).reshape(d*d,d*d)
    b = np.kron(basis(n)[0],basis(n)[0])
    return 2-2*np.sum(R*joint.T).real, 2-2*np.dot(b,joint.diagonal().real)


def run(n, mode):
    (T, x), (U, y) = programs(n, mode)
    C,D = marginal_expansion(T,n),marginal_expansion(U,n)
    f,h = C*np.sqrt(x), (D*np.sqrt(y)).transpose(0,1,3,2)
    _, labels, _, _, lam = basis(n)
    true = 2-2*np.vdot(f, h*lam[:,None,None,None]).real
    independent = 2-2*np.vdot(f[0],h[0]).real
    assert max(abs(z-w) for z,w in zip(direct(T,U,x,y,n),(true,independent))) < eps
    assert norm2(f[lam!=1])+norm2(h[lam!=1]) <= 1.5*true+eps
    assert norm2((f-h)[lam==1]) <= true+eps
    left = side(T,x,y,n,C,true)
    right = side(U,y,x,n,D,true)
    assert independent <= 3.5*true+3*(left+right)+eps
    if mode == "joint" and n > 1:
        assert norm2(f[(labels.sum(1)==1)]) < eps and left > 0
    if mode == "growing":
        assert independent >= 2*alpha-eps and true <= 2*alpha**2/((1-4*alpha)*n)+eps
    print("%s n=%d e^2=%.11g d=%.11g G=%.11g %.11g" % (mode,n,true,independent,left,right))


if __name__ == "__main__":
    assert np.linalg.eigvalsh(rho.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4))[0] < 0
    gram = np.array([[np.trace(rho@np.kron(x.T,y)) for y in base] for x in base])
    assert np.linalg.norm(gram-np.diag(corr)) < eps
    for count in range(1,5):
        for variant in ("collective","joint","growing","skew","loss"):
            run(count, variant)
