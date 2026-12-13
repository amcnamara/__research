"""Independent correlated test and rational limits for incident-line field proposals."""

from collections import Counter
from itertools import product
from fractions import Fraction as F

from decode_affine_prism_by_all_incident_lines import AffineDecoder
from deterministic_tensor_lists_for_affine_prism_votes import BinaryLists
from field_anchors_for_incident_prism_lists import FieldAnchors
from majority_on_uniform_reached_regular_syndromes import Evaluation

Q = range(4)
mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))


def pi(a,h):
    return (a & h).bit_count() % 2


forms = tuple((pi(1,h),pi(x,h)) for x,h in product(Q,Q))
field = {(a,b):tuple(a*i ^ b*j for i,j in forms) for a,b in product(Q,Q)}


def project(u,h):
    return tuple(None if x is None else pi(x,h) for x in u)


def dist(u,v):
    return sum(1 if b is None else 2*int(a!=b) for a,b in zip(u,v))


def candidates(u):
    return {p for p,v in field.items() if
            max(dist(project(v,h),project(u,h)) for h in Q)<=13}


def table():
    raw = AffineDecoder.printed(4,2,2,2)
    reader = FieldAnchors(raw,BinaryLists(Evaluation(4,7,2),1),
                          [i+2*j for i,j in forms],2,3)
    A = [(1,z) for z in Q]
    true = tuple(u for r in zip(*(field[p] for p in A)) for u in r)
    hdr = [i for i,p in enumerate(forms) if any(p)]
    zeros = [i for i,p in enumerate(forms) if not any(p)]
    data=[]
    for z,p in enumerate(A):
        c=list(field[p])
        if z==3:
            c=list(field[3,0])
        else:
            for i in hdr[1:]: c[i]=None
            c[hdr[0]] ^= 1+z
            c[zeros[0]] ^= 3-z
        data.append(tuple(c))
    readings = tuple(a for r in zip(*data) for a in r)
    check = [candidates(u) for u in data]
    observed,_ = reader.lists(readings)
    assert observed == [tuple(sorted(field[p] for p in C)) for C in check]
    print("numbers",Counter(forms),[dist(field[p],r) for p,r in zip(A,data)],list(map(len,check)))
    tally=Counter()
    for z in Q:
        for p in check[z]:
            for w in Q:
                raw_ok = p[0]^mul[p[1]][w] == 1^mul[z][w]
                projected = all(pi(p[0],h)^mul[pi(p[1],h)][w]==pi(1,h)^mul[pi(z,h)][w] for h in Q)
                assert projected==reader.supports(z,field[p],w,field[A[w]])
                tally[raw_ok,projected,p==A[z]]+=1
    assert tally == {(False,False,False):167, (True,False,False):21,
                     (True,True,False):20, (True,True,True):12}
    assert list(map(len,check)) == [16,16,16,7]
    assert [dist(field[p],r) for p,r in zip(A,data)] == [13,13,13,20]
    assert A[3] not in check[3]
    answers = set(reader.proposals(readings))
    assert len(answers) == 8 and true in answers and reader.log["branches"] == 1104
    # Every returned table is a symmetric polynomial on the two axes.
    assert answers == {tuple(a*i ^ b*j ^ mul[b*i ^ c*j][x]
                      for i,j in forms for x in Q)
                      for a,b,c in product(range(2),repeat=3)}
    print(tally, reader.log)


def atanh(u):
    """Bracket 2 atanh(u) with a geometric tail."""
    z = sum(2*u**(2*k+1)/(2*k+1) for k in range(24))
    return z,z+2*u**49/(49*(1-u*u))


def price(x):
    # F'(x) in nats is log(4/sqrt(7)) + sum c_j x^j/j.
    assert 0 < x < F(1,8)
    ln2_lo,ln2_hi = atanh(F(1,3))
    extra_lo,extra_hi = atanh(F(1,15))  # log(8/7)
    extra = sum((((4*x)**j+(4*x/7)**j)/2-x**j)/(j*(j+1)) for j in range(1,23))
    tail = (4*x)**23/(1-4*x)
    return (x*(F(1,2)+(extra_lo/2+extra)/ln2_hi),
            x*(F(1,2)+(extra_hi/2+extra+tail)/ln2_lo))


def rates():
    from math import ceil, isqrt
    b = F(63,128)
    for den in (8,10,100,1000,10**6):
        for d in range(4,45):
            m = ceil(F(2,3)**(d-1)/b**d)
            shift = F(m,2**d)
            if shift <= F(1,16*den):
                break
        r = d-1
        R = [F(108*r+r-j,256*r)*b**(j-1) for j in range(1,r+1)]
        assert R[0] < F(43,100)
        for j in range(1,r):
            assert min(b*R[j-1],b**j*R[0])-R[j] >= b**j/(256*r)
        delta = F(31,16)*R[-1]
        a = (m-1)*delta
        u = a*(a+2)
        # tau = sqrt(a^2+2a)-a. Enclose before evaluating the price.
        radix = 2**100
        i = isqrt(radix**2*u.numerator//u.denominator)
        lo,hi = F(i,radix)-a,F(i+1,radix)-a
        assert lo**2 <= 2*a*(1-lo) and hi**2 >= 2*a*(1-hi)
        theta = (1-hi)*m*delta/2
        low = price(theta)[0]
        high = price((1-lo)*m*delta/2)[1]
        start,end = price(shift)
        assert high-low < F(1,10**18) and end-start < F(1,10**18)
        assert (low>end if d!=44 else high<start)
        if d==20:
            assert theta*F(63,64) > shift
            assert low > F("0.00043052963") and end < F("0.00036944037")
            assert low-end > F("0.00006108926")
        print("order, slots, cost, lower, upper, gap",d,m,*map(float,(theta,low,end,low-end)))


def singular():
    """The two polynomial roots coalesce through the third coefficient."""
    from weak_literal_advice import Field, polynomial_roots

    # X^7 (Y+1+X)^8 (Y+1+X+X^3)^2 (Y^2+X). Inseparability
    # leaves the last factor with no polynomial root.
    terms = {(7,0)}
    for factor in (((0,8),(0,0),(8,0)), ((0,2),(0,0),(2,0),(6,0)), ((0,2),(1,0))):
        terms = {key for key,n in Counter((i+u,j+v) for i,j in terms for u,v in factor).items()
                 if n%2}
    got = polynomial_roots({t:1 for t in terms},5,Field(7))
    assert got == {(1,1,0,0,0),(1,1,0,1,0)}
    print("polynomial roots", sorted(got))


def soft():
    # No rounding of a negative or subunit multiplicity can create a constraint.
    for ell in (6,8,16,20):
        q = 2**ell
        for score in range(-q,q+1):
            mult = max(0,256*score//q-1)
            assert q*q*mult*(mult+1) <= (256*score)**2
            assert q*(mult+2) >= 256*score
        assert sum(33*q+1-k*q//64 for k in range(2113)) > 32768*q
    assert 256*F(14,100)-2 > 33


if __name__ == "__main__":
    table()
    singular()
    soft()
    rates()
