"""Finite character envelopes. Preserve all gate interactions at one hit.

The lower comparison in compare() uses a UNIFORM fixed-size subset.
It is a diagnostic. The polynomial implementation uses field samples,
separately checked on actual signed inputs.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import comb, log


def quadratic(n=5):
    """Visible bits 0 and 1. Fix the outside Fourier character to zero.
    Outside linear monomials sweep every character.
    """
    total = 1<<(1<<n)
    coord = [sum(1<<x for x in range(1<<n) if x>>i&1) for i in range(n)]
    linear = [total-1]+coord
    quad = [a&b for a,b in combinations(coord,2)]
    # Skip the four visible monomials, which only change signs.
    terms = linear[3:]+quad[1:]
    row = (total-1)//15
    def check(p):
        a,b,c,d = (abs((1<<(n-2))-2*(p&(row<<j)).bit_count()) for j in range(4))
        return a*a+b*b+c*c+d*d,2*d*(b+c)
    coeffs = [0]
    for term in terms:
        coeffs += [v^term for v in coeffs]
    counts = Counter()
    for p in coeffs:
        E,V = check(p)
        assert E>=V
        counts[E==V,E>0] += 1
    hostile = coord[2]&~coord[0]&~coord[1]
    E,V = check(hostile)
    assert V*3==E*4
    print('quadratic',n,len(coeffs),dict(counts),'cubic',V,E,flush=True)


def numbers(n,j):
    """Half a Krawtchouk column, using reflection for absolute values."""
    c,h = 0,comb(n,j)
    Y = [h]
    for i in range(n//2):
        c,h = h,((n-2*j)*h-i*c)//(n-i)
        Y.append(h)
    return Y


def neighbourhood(Y,b):
    """Absolute value maximised in the radius-b interval after reflection."""
    Q = deque()
    z = 0
    for w in range(len(Y)):
        while Q and Q[0]<w-b:
            Q.popleft()
        while z<min(len(Y),w+b+1):
            while Q and abs(Y[Q[-1]])<=abs(Y[z]):
                Q.pop()
            Q.append(z)
            z += 1
        yield abs(Y[Q[0]])


def bound(N,r,q,ell,J,b):
    """Upper bound on twice the success excess over one half."""
    assert r%2==0 and q<=min(r,N-r) and 0<ell<=q
    n = N-q
    M = comb(N,r)
    Y = numbers(n,r)
    P = numbers(n,r-1)
    # The empty subset of the controls charges all q endpoints. An
    # unchanged varying cell leaves the ordinary parity contribution.
    scores = [-x+q*abs(y) for x,y in zip(Y,P,strict=True)]
    for s in range(1,J+1):
        cost = ell*comb(J,s)
        for w,x in enumerate(neighbourhood(P,s*b)):
            scores[w] += cost*x
    for j in range(2,q+1):
        cost = comb(q,j)<<J
        for w,x in enumerate(neighbourhood(numbers(n,r-j),J*b)):
            scores[w] += cost*x
    plain = -min(numbers(N,r))
    return Fraction(min(max(scores),plain+ell*M*r//N),M)


def tilt_one(N,r,ell,W):
    """Uniform width W and ell independent targets."""
    Y = numbers(N,r)
    t = Fraction(Y[min(W,N-W)],Y[0])
    odd = (1-Fraction(N-2*r,N)**ell)/2
    return odd-(1-odd)*t


def compare(k,h,J):
    N,r = k*k,2*k
    for x in (-1,0,1,2):
        b = round(N*(log(N/r)+x)/(2*J*r))
        lower = max(Fraction(0),*(tilt_one(N,r,h-j,j*b) for j in range(1,h)))
        upper = Fraction(-min(numbers(N,r)),comb(N,r))
        for j in range(h):
            l = h-j
            q = 2*l
            # At full usage this q suffices. Fewer varying cells are priced
            # separately by the union cap and the fewer-wide-controls bound.
            upper = max(upper,bound(N,r,q,l,j,b))
            for u in range(1,l):
                upper = max(upper,bound(N,r,2*u+4*(l-u),u,j,b))
        assert lower<=upper
        print(k,h,J,x,b,*[round(float(t*N/r),6) for t in (lower,upper)],flush=True)


def direct():
    tests = 0
    for n in range(3,28):
        for j in range(n+1):
            Y = numbers(n,j)
            brute = [sum((-1)**i*comb(w,i)*comb(n-w,j-i) for i in range(j+1))
                     for w in range(n+1)]
            assert Y==brute[:len(Y)]
            for b in range(0,n+1):
                inp = [max(map(abs,brute[max(w-b,0):w+b+1])) for w in range(len(Y))]
                assert inp==list(neighbourhood(Y,b))
                tests += 1
    print('windows',tests)


if __name__=='__main__':
    direct()
    quadratic(6)
    compare(128,2,1)
    compare(128,3,1)
    compare(128,3,2)
