"""Direct rational matched equations on physical local supports."""
from sympy import Matrix, eye, zeros, diag, kronecker_product as kron


def tags(kind):
    # Columns are linearly independent, with overlapping nonorthogonal pairs.
    return {"A":Matrix([[1,0,0],[0,1,1],[0,0,1]]),
            "B":Matrix([[1,1,0],[0,1,0],[0,0,1]]),
            "all":Matrix([[1,1,1],[0,1,0],[0,0,1]])}[kind]


def support(a,b):
    # Each column is a bipartite vector, stored as its coefficient matrix.
    return [kron(a[:,j]*b[:,j].T,P)
            for j in range(3)
            for P in (diag(1,0),Matrix([[0,1],[1,0]]))]


def solve(S):
    n = S[0].rows
    # Unknowns are X,Y in X P=P Y^T for every input vector P.
    units = [eye(n)[:,i]*eye(n)[j,:] for i in range(n) for j in range(n)]
    sys = Matrix.vstack(*(Matrix.hstack(*[M.reshape(n*n,1) for M in
            [X*P for X in units]+[-P*Y.T for Y in units]]) for P in S))
    pairs = [(v[:n*n,:].reshape(n,n),v[n*n:,:].reshape(n,n)) for v in sys.nullspace()]
    return list(zip(*pairs))


def selfadjoint(A):
    # Double the real parameters to include every complex operator.
    n = A[0].rows
    real = Matrix.hstack(*[(X-X.T).reshape(n*n,1) for X in A])
    imag = Matrix.hstack(*[(X+X.T).reshape(n*n,1) for X in A])
    return diag(real,imag)


def criterion(A,B):
    d = 2*len(A)
    left,right = selfadjoint(A),selfadjoint(B)
    return d-left.rank(), d-right.rank(), d-Matrix.vstack(left,right).rank()


def certificate(A):
    # The columns u_j of S=tags("all") are not normalized.
    S = tags("all")
    H = zeros(3)
    for i,j in [(0,1),(0,2)]:
        a,b = S[:,i],S[:,j]
        H += a*a.T/a.dot(a)+b*b.T/b.dot(b)-(a*b.T+b*a.T)/a.dot(b)
    H = kron(H,diag(1,0))+kron(S*S.T,diag(-1,1))
    assert all((H*X).trace()==0 for X in A)
    C = Matrix([[(H*X.T*Y).trace() for Y in A] for X in A])
    assert C.rank()==len(A)-1 and C.is_positive_semidefinite
    return C.rank()


def test(i,j):
    a,b = tags(i),tags(j)
    S = support(a,b)
    assert Matrix.hstack(*S).rank()==Matrix.hstack(*(P.T for P in S)).rank()==6
    assert sum(S[1::2],zeros(6)).det()!=0
    X,Y = solve(S)
    assert len(X)==6
    dims = criterion(X,Y)
    if i=="all":
        assert certificate(X)==5
    else:
        # A readable tag on the left, matched by a possibly oblique idempotent.
        D = diag(1,0,0)
        L,R = (kron(U*D*U.inv(),eye(2)) for U in (a,b))
        assert L*L==L and L.T==L and R*R==R
        assert all(L*P==P*R.T for P in S)
        assert L.T*L+(eye(6)-L).T*(eye(6)-L)==eye(6)
        assert (R.T==R)==(i==j)
    if j=="B":
        D = diag(0,0,1)
        L,R = (kron(U*D*U.inv(),eye(2)) for U in (a,b))
        assert R*R==R and R.T==R and L.T!=L
        assert all(L*P==P*R.T for P in S)
    # In the ambient singular presentation each zero row would give an
    # irrelevant perfectly readable projection without support compression.
    padded = [diag(P,0) for P in S]
    Z = diag(0,0,0,0,0,0,1)
    assert all(Z*P==P*Z.T==zeros(7) for P in padded)
    # Compressing onto the local supports removes the spurious projection.
    assert Z[:6,:6]==zeros(6)
    if i=="A" and j=="B":
        for sign in (-1,1):
            V = sum(S[1::2],zeros(6))
            T = S[0]-S[2]+2*S[4]+sign*(S[1]+3*S[3]-4*S[5])
            A,B = solve([V,T])
            d = criterion(A,B)
            assert d[0]>=2 and d[1]>=2
            print("regular pencil",sign,len(A),d)
    print("tags",i,j,"basis",len(X),"Hermitian dimensions",dims,"ambient",7)
    return dims


if __name__=="__main__":
    assert test("all","all")== (1,1,1)
    assert test("all","B")== (1,2,1)
    assert test("A","B")== (2,2,1)
    assert test("A","A")== (2,2,2)
