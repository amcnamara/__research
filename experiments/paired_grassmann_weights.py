"""Exact small Grassmann evaluations and signed transversal density formulas."""
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product
from math import prod
from random import Random


def rank(xs):
    piv = {}
    for v in xs:
        while v and v.bit_length() in piv:
            v ^= piv[v.bit_length()]
        if v:
            piv[v.bit_length()] = v
    return len(piv)


def independent(xs):
    out = []
    for x in xs:
        if rank(out+[x]) > len(out):
            out.append(x)
    return out


def orthogonal_basis(rows, n):
    reduced = [r for r in rows if r]
    pivots = []
    for col in range(n):
        r = len(pivots)
        pivot = next((i for i in range(r,len(reduced)) if reduced[i]>>col&1),None)
        if pivot is None:
            continue
        reduced[r], reduced[pivot] = reduced[pivot], reduced[r]
        for i in range(len(reduced)):
            if i != r and reduced[i]>>col&1:
                reduced[i] ^= reduced[r]
        pivots.append(col)
    return [(1<<j) | sum(((row>>j)&1)<<i for i,row in zip(pivots,reduced))
            for j in range(n) if j not in pivots]


def inj(n, k):
    return 0 if k > n else prod(2**n-2**i for i in range(k))


def p(n):
    return Fr(inj(n,n), 2**(n*n))


def gauss_binom(n,k):
    return inj(n,k)//inj(k,k) if 0 <= k <= n else 0


def subspaces(n, k):
    for piv in combinations(range(n), k):
        free = [(i,j) for i,v in enumerate(piv) for j in range(v+1,n) if j not in piv]
        for mask in range(1 << len(free)):
            rows = [1 << v for v in piv]
            for bit,(i,j) in enumerate(free):
                if mask >> bit & 1:
                    rows[i] ^= 1 << j
            yield rows


def histogram(n):
    hist = Counter()
    for rows in subspaces(2*n,n):
        cols = [sum(((r >> j)&1) << i for i,r in enumerate(rows)) for j in range(2*n)]
        mask = 0
        for x in range(2**n):
            if rank(cols[2*i+((x>>i)&1)] for i in range(n)) == n:
                mask |= 1 << x
        hist[mask] += inj(n,n)
    return hist


def direct(hist, n, truth):
    return Fr(sum(v for m,v in hist.items() if (truth&m).bit_count()%2),2**(2*n*n))


def cube(vec):
    return sum(1 << x for x in range(2**len(vec)) if
               all(a & (1 << ((x>>i)&1)) for i,a in enumerate(vec)))


def essential(truth,n):
    k = 0
    for i in range(n):
        slices = [sum(((truth >> (x | (v << i))) & 1) << x for x in range(2**n)
                      if not (x >> i & 1)) for v in range(2)]
        k += rank(slices)==2
    return k


@lru_cache(None)
def success(m,d,b,c):
    total = Fr(0)
    for i,j in product(range(m+1),repeat=2):
        mu = (-1)**(i+j) * 2**(i*(i-1)//2+j*(j-1)//2)
        for k in range(max(0,i+j-m), min(i,j,m-d)+1):
            count = (gauss_binom(m-d,k)*gauss_binom(m-k,i-k)*gauss_binom(m-i,j-k)
                     *2**((i-k)*(j-k)))
            total += Fr(mu*count, 2**(m*(i+j-k)+b*i+c*j))
    return total


def triple(vs):
    n = len(vs[0])
    a=b=c=d=0
    for x,y,z in zip(*vs):
        if x==y==z: continue
        if y==z: a+=1
        elif x==z: b+=1
        elif x==y: c+=1
        else: d+=1
    joint = p(n)*p(b)*p(c)*success(a+d,d,b,c)
    pairs = sum(p(n)*p(sum(x!=y for x,y in zip(v,w))) for v,w in combinations(vs,2))
    return 3*p(n)-2*pairs+4*joint


def det_terms(mcols, bcols, types, b):
    n = len(types)
    result = 0
    for k in range(3):
        for replace in combinations(range(n),k):
            vals = [0]
            for i in replace:
                vals += [x ^ types[i] for x in vals]
            difference = vals.count(b)%2
            if difference:
                cols = list(mcols)
                for i in replace:
                    cols[i] = bcols[i]
                result ^= rank(cols)==n
    return int(result)


def quad_probability(n, evaluate):
    c = evaluate(0)
    base = [1<<i for i in range(n)]
    linear = [evaluate(x)^c for x in base]
    polar = [0]*n
    for i,j in combinations(range(n),2):
        if evaluate(base[i]^base[j])^linear[i]^linear[j]^c:
            polar[i] |= 1<<j
            polar[j] |= 1<<i
    def phase(v):
        value=0
        while v:
            one=v&-v
            i=one.bit_length()-1
            v ^= one
            value ^= linear[i] ^ ((polar[i]&v).bit_count()%2)
        return value
    def pairing(x,y):
        return phase(x^y)^phase(x)^phase(y)
    sign=(-1)**c
    while base:
        pair = next(((x,y) for i,x in enumerate(base) for y in base[i+1:] if pairing(x,y)),None)
        if pair is None:
            if any(phase(v) for v in base): return Fr(1,2)
            sign <<= len(base)
            break
        x,y=pair
        sign *= -2 if phase(x) and phase(y) else 2
        base=[v^(x if pairing(v,y) else 0)^(y if pairing(v,x) else 0)
              for v in base if v!=x and v!=y]
    return (1-Fr(sign, 2**n))/2


def syndrome_density(types, b):
    n=len(types)
    types=sorted(types)
    sizes=[types.count(a) for a in sorted(set(types))]
    total=Fr(0)
    for j in range(min(2,n)+1):
        spaces = [v for i in range(j+1) for v in subspaces(j,i)]
        for kernels in product(spaces, repeat=len(sizes)):
            forms=[orthogonal_basis(ker,j) for ker in kernels]
            multiplicity=prod(inj(m,len(f)) for m,f in zip(sizes,forms))
            if not multiplicity or rank(v for f in forms for v in f)!=j: continue
            rows=[v for m,f in zip(sizes,forms) for v in f+[0]*(m-len(f))]
            embedding=[sum(((v>>i)&1)<<t for t,v in enumerate(rows)) for i in range(j)]
            orth=orthogonal_basis(embedding,n)
            mcols=[sum(((v>>i)&1)<<t for t,v in enumerate(orth)) for i in range(n)]
            def evaluate(bits):
                cols=[(bits>>(n*i))%(2**n) for i in range(n)]
                return det_terms(mcols,cols,types,b)
            total += multiplicity*inj(n,n-j)*quad_probability(n*n,evaluate)/inj(j,j)
    return total/(2**(n*n))


def cover_test(truth,n):
    full=(1<<(2**n))-1
    remaining=truth
    cubes=[]
    while remaining and len(cubes)<3:
        word=(remaining&-remaining).bit_length()-1
        vec=[1<<((word>>i)&1) for i in range(n)]
        for i in range(n):
            old=vec[i]
            vec[i]=3
            if cube(vec)&(full^truth):
                vec[i]=old
        cubes.append(cube(vec))
        remaining &= ~cubes[-1]
    if remaining: return False
    return not truth or any(not (truth&~(x|y)) for x in cubes for y in cubes)


def main():
    rng=Random(916)
    tables=triples=pairs=twocheck=covers=0
    for n in (1,2,3):
        hist=histogram(n)
        weights=[direct(hist,n,t) for t in range(2**(2**n))]
        for t,density in enumerate(weights[1:],1):
            k=essential(t,n)
            assert (density==p(n))==(k==0)
            assert (density==Fr(5,4)*p(n))==(k==2)
            tables+=1
        for x,y in combinations(range(2**n),2):
            assert weights[(1<<x)|(1<<y)]==2*p(n)*(1-p((x^y).bit_count()))
            pairs+=1
        vs=list(product((1,2,3),repeat=n))
        acceptable={0}|{cube(x)|cube(y) for x in vs for y in vs}
        for mask in range(2**(2**n)):
            assert cover_test(mask,n)==(mask in acceptable)
            covers+=1
        tests=list(product(vs,repeat=3)) if n<=2 else [rng.choices(vs,k=3) for _ in range(420)]
        for t in tests:
            assert triple(t)==weights[cube(t[0])^cube(t[1])^cube(t[2])]
            triples+=1
        for mask in range(1,2**n):
            for target in range(2):
                truth=sum(1<<i for i in range(2**n) if (i&mask).bit_count()%2==target)
                assert weights[truth]==p(n)*(Fr(3,2)-Fr(1,2**mask.bit_count()))
        for types in combinations(range(4),n):
            for b in range(4):
                truth=0
                for i in range(2**n):
                    a=0
                    for j,c in enumerate(types):
                        if i>>j&1: a ^= c
                    truth |= int(a==b)<<i
                assert syndrome_density(types,b)==weights[truth]
                twocheck+=1
        for types in [(1,)*n,(3,)*n]:
            for b in (0,1):
                truth=sum(1<<i for i in range(2**n) if (types[0] if i.bit_count()%2 else 0)==b)
                assert syndrome_density(types,b)==weights[truth]
                twocheck+=1
    for b in range(4):
        assert syndrome_density([0,1,2,3],b)==p(4)*syndrome_density([1,2,3],b)/p(3)
        twocheck+=1
    print(f"{covers} cube-cover decisions; {tables} nonzero tables; {pairs} word pairs; {triples} three-cube sums; "
          f"{twocheck} two-syndrome comparisons incl dependent checks")


if __name__=='__main__':
    main()
