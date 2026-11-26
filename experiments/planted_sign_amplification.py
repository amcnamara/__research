"""Direct checks of planted uniform signs, cluster comparison and Gaussian flag bounds."""
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random


def rank(cols):
    piv = {}
    for col in cols:
        x = col
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)


def inj(n, k):
    return prod((1 << n) - (1 << i) for i in range(k)) if k <= n else 0


def gaussian(n, k):
    return inj(n, k) // inj(k, k) if 0 <= k <= n else 0


def p(n):
    return Fraction(inj(n,n), 1 << (n*n))


def sign(pairs, words):
    return sum(rank([pair[(w>>i)&1] for i,pair in enumerate(pairs)])==len(pairs)
               for w in words) % 2


def planted_words(m, payload, t, j):
    guard_sites = t*j
    active = 1 << guard_sites
    masks = [0] + [((1<<j)-1) << (j*a) for a in range(t)]
    return [0] + [active | mask | (word << (guard_sites+1))
                  for mask in masks for word in payload]


def test_raw_conditioning():
    rng = Random(40912)
    tested = 0
    for m,t,j in ((1,2,1),(2,2,1),(2,2,2),(3,3,2)):
        g = t*j
        N = m+g+1
        for _ in range(70):
            payload=[w for w in range(1<<m) if rng.randrange(2)]
            sites=[(1<<i, rng.randrange(1<<N)) for i in range(g)]
            sites += [(rng.randrange(1<<N), 1<<g)]
            sites += [tuple(rng.randrange(1<<N) for _ in range(2)) for _ in range(m)]
            words=planted_words(m,payload,t,j)
            zero_terms = words[:1+len(payload)]
            got=sign(sites, zero_terms)
            for a in range(t):
                def proj(col):
                    return ((col>>(j*a)) & ((1<<j)-1)) | ((col>>(g+1))<<j)
                local=[(0,proj(sites[a*j+i][1])) for i in range(j)]
                local += [tuple(proj(col) for col in pair) for pair in sites[g+1:]]
                got ^= sign(local,[(w<<j)|((1<<j)-1) for w in payload])
            assert got == sign(sites,words)
            tested += 1
    return tested


def test_width_three():
    tests = 0
    examples = [((1,-2,3),()), ((1,),(-1,)), ((1,2,-3),(-1,2,3)), ((-2,),(2,3))]
    for source in examples:
        n=3
        m=n+sum(len(row)==3 for row in source)
        for t,j in ((1,2),(2,1),(2,2)):
            b=t*j+1
            raw=[]
            for a in range(t):
                flag=a*j+1
                raw.append((-flag,b))
                for h in range(1,j):
                    raw += [(-flag,flag+h),(flag,-flag-h)]
                for prev in range(a):
                    raw.append((-flag,-(prev*j+1)))
            raw += [(b,-(b+i+1)) for i in range(m)]
            idx=n+1
            for row in source:
                lifted=[(1 if a>0 else -1)*(b+abs(a)) for a in row]
                if len(row)==3:
                    raw += [(-b,lifted[0],b+idx),(-(b+idx),lifted[1],lifted[2])]
                    idx+=1
                else:
                    raw.append(tuple([-b]+lifted))
            def sat(word, clauses):
                return all(any(((word>>(abs(v)-1))&1)==(v>0) for v in row) for row in clauses)
            actual={w for w in range(1<<(b+m)) if sat(w,raw)}
            payload={w>>b for w in actual if w&(1<<(b-1))}
            originals={w for w in range(1<<n) if sat(w,source)}
            assert {w% (1<<n) for w in payload}==originals
            assert actual==set(planted_words(m,payload,t,j))
            assert max(map(len,raw))<=3
            tests+=1
    return tests


def test_comparator():
    count=0
    for n,s in [(1,1),(2,1),(3,1),(2,2)]:
        cases=[[0],[0,1]] if s==1 else [[0],[0,3],[0,1,2]]
        for flat in product(range(1<<n), repeat=2*s):
            Z=[flat[2*i:2*i+2] for i in range(s)]
            W={sum(((row&col).bit_count()%2)<<j for j,col in enumerate(flat))
               for row in range(1<<n)}
            for cluster in cases:
                direct=0
                for out in product(range(1<<n), repeat=n-s):
                    direct+=sum(rank(list(out)+[pair[(w>>i)&1] for i,pair in enumerate(Z)])==n
                                for w in cluster)%2
                direct=Fraction(direct,1<<(n*(n-s)))
                total=0
                for rows in product(W,repeat=s):
                    cols=[sum(((row>>j)&1)<<k for k,row in enumerate(rows)) for j in range(2*s)]
                    total+=sign([cols[2*i:2*i+2] for i in range(s)],cluster)
                independent=p(n-s)/p(s)*Fraction(total,len(W)**s)
                assert direct==independent
                count+=1
    return count


def test_joint_moments():
    n=3
    count=0
    for words in ((0,1),(0,3),(0,1,2),(0,2,3)):
        sites=2
        total=0
        for array in product(range(1<<n),repeat=2*sites):
            cols=[array[2*i:2*i+2] for i in range(sites)]
            kernels=[n-rank([cols[i][(w>>i)&1] for i in range(sites)]) for w in words]
            total+=prod((1<<k)-1 for k in kernels)
        measured=Fraction(total,1<<(2*n*sites))
        predicted=0
        for image in product(range(1,1<<n), repeat=len(words)):
            cost=0
            for i in range(sites):
                for bit in (0,1):
                    cost+=rank([v for w,v in zip(words,image) if (w>>i)&1==bit])
            predicted+=Fraction(1,1<<cost)
        assert measured==predicted
        independent=Fraction((1<<n)-1,1<<sites)**len(words)
        assert measured>=independent
        count+=1
    return count


def test_flags():
    checks=0
    def T(h,k):
        return sum((-1)**r*(1<<(r*(r-1)//2))*gaussian(k,r) for r in range(h+1))
    for n in range(9):
        for s in range(n+1):
            for R in (2,4,6):
                estimates=[]
                for k in range(s,n+1):
                    A=gaussian(k,s)*T(R,k-s)
                    B=gaussian(k,s)*T(R-1,k-s)
                    assert B <= (k==s) <= A
                    # Count outside n by n-s matrices of rank n-k.
                    prob=Fraction(gaussian(n,k)*inj(n-s,n-k),1<<(n*(n-s)))
                    estimates.append(prob*(A-B))
                flags=gaussian(n,s+R)*gaussian(s+R,s)
                exact=Fraction((1<<(R*(R-1)//2))*flags,1<<((n-s)*(s+R)))
                assert sum(estimates)==exact
                checks+=1
    return checks


if __name__=="__main__":
    print("Uniform determinant parity versus private-block contraction:",test_raw_conditioning())
    print("Exhaustive actual width-three payload and selector transformations:",test_width_three())
    print("All exposed-column arrays in cluster comparator tests:",test_comparator())
    print("Joint kernel moments checked against literal arrays:",test_joint_moments())
    print("Conditional flag upper/lower bounds and expected gaps:",test_flags())
