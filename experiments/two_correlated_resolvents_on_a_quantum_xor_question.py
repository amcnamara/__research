"""Finite GUE controls for joint rounding. No free-group or Chebyshev implementation."""
from itertools import product
from math import pi
import numpy as np

dag = lambda x: x.conj().T
op = lambda x: np.linalg.norm(x, 2)


def test_lists(rng):
    """Non-normal input lists. Both row and column slack, padded on distinct labels."""
    def make(n):
        z = rng.normal(size=(2,n,n)) + 1j*rng.normal(size=(2,n,n))
        z /= 2*max(np.linalg.norm(t) for t in z)

        def fill(t):
            a, v = np.linalg.eigh(np.eye(n)-t)
            return (v*np.sqrt(a)) @ dag(v)

        out = [np.block([[0*t,t], [dag(t),0*t]]) for t in z]
        out.append(np.kron(np.diag([1,0]), fill(sum(t@dag(t) for t in z))))
        out.append(np.kron(np.diag([0,1]), fill(sum(dag(t)@t for t in z))))
        assert op(sum(t@t for t in out)-np.eye(2*n)) < 4e-15
        return out

    A, B = make(2), make(3)
    A += [np.zeros_like(A[0])]*2
    B[2:2] = [np.zeros_like(B[0])]*2
    return A, B


def pairings(indices):
    if not indices:
        yield []
        return
    for k, y in enumerate(indices[1:]):
        for tail in pairings(indices[1:k+1]+indices[k+2:]):
            yield [(indices[0], y)]+tail


def faces(pairs):
    """Count free matrix-index labels from the GUE Kronecker deltas."""
    n = 2*len(pairs)
    next_index = {k:(v+1) % n for x,y in pairs for k,v in ((x,y),(y,x))}
    count = 0
    while next_index:
        x = next(iter(next_index))
        count += 1
        while x in next_index:
            x = next_index.pop(x)
    return count


def moments(A, B, R):
    wrong = sum(np.kron(a@b,y@x) for a,x in zip(A,B) for b,y in zip(A,B))
    miss = np.linalg.norm(R@R-wrong)
    assert miss > .09
    for n in (2, 3):
        T = [np.zeros_like(R), np.zeros_like(R)]
        for P in pairings(list(range(2*n))):
            g2 = n+1-faces(P)
            assert g2 in (0, 2)
            L = np.zeros_like(R)
            for labels in product(range(len(A)), repeat=n):
                u = [0]*(2*n)
                for (i,j),v in zip(P,labels):
                    u[i] = u[j] = v
                L += np.kron(np.linalg.multi_dot([A[i] for i in u[:n]]),
                             np.linalg.multi_dot([B[i] for i in u[n:][::-1]]))
            assert op(L) < 1+1e-12
            T[g2//2] += L
        predicted = np.eye(len(R))+R@R if n == 2 else 4*R+R@R@R
        assert op(T[0]-predicted) < 1e-13
        assert op(T[1]) > .05
        print(f"order {2*n}, crossing coefficient {op(T[1]):.8f}, wrong order {miss:.8f}")


def hermitian_basis(D):
    """Orthonormal Gaussian directions before the 1/sqrt(D) rescaling."""
    for i in range(D):
        for j in range(i+1):
            t = np.zeros((D,D), dtype=complex)
            t[i,j] = 1
            if i == j:
                yield t
            else:
                yield (t+dag(t))/np.sqrt(2)
                yield 1j*(t-dag(t))/np.sqrt(2)


def epr(X, Y, D):
    a, b = len(X)//D, len(Y)//D
    return np.einsum("aibj,cidj->acbd",
                     X.reshape(a,D,a,D),Y.reshape(b,D,b,D)).reshape(a*b,a*b)/D


def direct(rng, A, B, R, D):
    basis = list(hermitian_basis(D))
    G = [sum(rng.normal()*t for t in basis)/np.sqrt(D) for _ in A]
    H = sum(np.kron(a,g) for a,g in zip(A,G))
    J = sum(np.kron(b,g.T) for b,g in zip(B,G))
    eye = np.eye(len(H))
    unit = np.eye(len(J))
    ex, ey = np.eye(len(A[0])), np.eye(len(B[0]))
    worst = 0.
    adverse = 0.
    for z, w in product((.5j,-.5j), (1.25j,-1.25j)):
        X = np.linalg.inv(z*eye-H)
        Y = np.linalg.inv(w*unit-J)
        V = epr(X,Y,D)
        x = epr(X,np.eye(D),D)
        y = epr(np.eye(D),Y,D)
        eta = sum(a@x@a for a in A)
        selfterm = np.kron(eta,ey) @ V
        cross = np.kron(ex,y) @ R @ V
        partial = np.zeros_like(x)
        full = np.zeros_like(V)
        joint = np.zeros_like(V)
        var = np.zeros_like(x)
        for a,b in zip(A,B):
            for t in basis:
                L = np.kron(a,t)/np.sqrt(D)
                M = np.kron(b,t.T)/np.sqrt(D)
                dX = X@L@X
                dY = Y@M@Y
                partial += epr(L@dX,np.eye(D),D)
                full += epr(L@dX,Y,D)
                joint += epr(L@X,dY,D)
                vx = epr(dX,np.eye(D),D)
                var += vx @ dag(vx)
        worst = max(worst, op(partial-eta@x), op(selfterm-full), op(cross-joint))
        assert op(var) <= len(x)/(D*abs(z)**4)
        adverse = max(adverse,op(joint-R@np.kron(ex,y)@V))
    assert worst < 1e-12 and adverse > .0001
    print(f"EPR {D}, 4 signs, exact derivative checks pass, wrong cross term {adverse:.8f}")


def smooth():
    # Even if there is a kernel, the response is defined there and contracts.
    a, b = .03, 1/.03
    s = np.array([-10., -1., -1.e-9, 0., 1.e-9, 1., 10.])
    f = (2/pi)*(np.arctan(s/a)-np.arctan(s/b))
    assert f[3] == 0 and np.array_equal(f,-f[::-1]) and max(abs(f)) < 1
    # Test all four imaginary-sign combinations against the independent
    # closed antiderivative after t = 1/h - h.
    nodes, weights = np.polynomial.legendre.leggauss(160)
    times = a + (b-a)*(1+nodes)/2
    weights *= (b-a)/2
    h = 2/(np.sqrt(4+times**2)+times)
    u = 2/(np.sqrt(4+a*a)+a)
    l = 2/(np.sqrt(4+b*b)+b)
    for r in (-1., -.87, 0., .39, 1.):
        t = np.outer(h,h)*r
        value = weights @ (2*np.outer(h,h)*(1/(1-t)-1/(1+t))) @ weights / pi**2
        expected = sum(((2/pi)*((u**j-l**j)/j+(u**(j+2)-l**(j+2))/(j+2)))**2 * r**j
                       for j in range(1,2001,2))
        assert abs(value-expected) < 1e-10
    print("singular and endpoint checks pass")


if __name__ == "__main__":
    rng = np.random.default_rng(90003)
    A, B = test_lists(rng)
    R = sum(np.kron(a,b) for a,b in zip(A,B))
    moments(A, B, R)
    for D in (2, 3, 5):
        direct(rng, A, B, R, D)
    smooth()
