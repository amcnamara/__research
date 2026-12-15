"""Finite-depth occupations by survival of specified subsets and a Bernoulli control."""
from fractions import Fraction as F
from itertools import product
from math import comb, log


def subsets(x):
    j = x
    while j:
        yield j
        j = (j-1)&x


def occupations(q,h):
    # d=3 tags, four or five hash bits. Count all linear maps. For each requested
    # subset count the right sides on which that WHOLE subset survives.
    counts = [0]*256
    for a,b,c in product(range(q), repeat=3):
        image = [1<<x for x in (0,a,b,a^b,c,c^a,c^b,c^a^b)]
        seen = [0]*256
        for j in range(1,256):
            bit = j&-j
            seen[j] = seen[j^bit] | image[bit.bit_length()-1]
            counts[j] += q-seen[j].bit_count()
    w = [F(c,q**4) for c in counts]
    moments = [F(h,q)] + [(1-y**h)/(q*(1-y)) for y in w[1:]]
    minima = [100]*3
    full = F(0)
    for t in range(1,256):
        m = t.bit_count()
        sums = [moments[0]]+[F(0)]*m
        for j in subsets(t):
            sums[j.bit_count()] += moments[j]
        # Coefficients of the expected generating function, expanded at one.
        occ = [sum((-1)**(k-j)*comb(k,j)*sums[k] for k in range(j,m+1))
               for j in range(m+1)]
        assert min(occ)>=0 and sum(occ)==F(h,q)
        for j in range(1,m+1):
            assert j*occ[j]>=1-m*F(q-1,q)**h-F(h*comb(j+1,2),q*q)
        value = sum(occ[j]*F(2,2**j) for j in range(1,m+1))
        for i,y in enumerate((occ[1],value,value+F(2,2**m))):
            minima[i] = min(minima[i],y)
        full = sum(occ[1:])
    print("255 starts",q,h,*[round(float(y),8) for y in minima],
          "full nonempty",round(float(full),8))
    assert abs(float(minima[1])-(1-((q-1)/q)**h))<1e-12


def price(n):
    return sum(F(2,j*2**j) for j in range(1,n+1))


def atom(n):
    assert n>=2
    return F(n,n-1)**(n-1)-F(n-1,n)


def exact():
    # Check every positive binomial occupancy for every starting size.
    tests = 0
    for n in range(2,22):
        u = F(1,n)
        R = atom(n)
        for m in range(1,n+1):
            assert price(n)-price(m) <= (price(n)-1)*F(2,2**m)
            for j in range(1,m+1):
                c = comb(m,j)
                missed = c*sum(comb(m-j,k)*(-1)**k*u**(j+k)/(j+k)
                               for k in range(m-j+1))
                paid = R*c*u**j*(1-u)**(m-j)
                assert 0<missed<=paid and (missed==paid)==(j==1 and m==n)
                tests += 1
    print("tail and endpoint checks",tests)


def dyadic(n):
    # One filter for both scores. All random choices have bounded length.
    K = n**3
    b = (n**4-1).bit_length()
    B = 1<<b
    weights = [(F(j,K),F(1,j)) for j in range(n*n,K)]
    weights += [(F(1,n),atom(n)),(F(1),price(n)-1)]
    total = sum(w for _,w in weights)
    before = 0
    cumulative = F(0)
    scores = [[0]*n for _ in range(2)]
    for p,w in weights:
        cumulative += w
        end = int(B*cumulative/total)
        a = int(p*B)
        for m in range(1,n+1):
            scores[0][m-1] += (end-before)*m*a*(B-a)**(m-1)
            scores[1][m-1] += (end-before)*2*((2*B-a)**m-(2*B-2*a)**m)
        before = end
    assert before==B
    safe = F(n*(n-1),2*B)+F(K+2+n,B)
    minima = []
    for i,row in enumerate(scores):
        got = min(F(s,B*(B<<i)**m) for m,s in enumerate(row,1))
        ideal = (price(n) if i else 1)
        assert float(got+safe)>=(float(ideal)-log(n)*n/K)/float(total)
        minima.append(round(float(got),7))
    print("bounded coins",n,b,B,"rates",*minima,"mass minus log",
          round(float(total)-log(n),7))


if __name__=="__main__":
    occupations(16,64)
    occupations(32,113)
    exact()
    for cap in (2,3,5,8,12,16):
        dyadic(cap)
