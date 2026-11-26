"""Binary degree-three two-output kernel: identities, holes and local dimensions."""

from itertools import combinations, product
from random import Random


def rank(cols):
    piv = {}
    for v in cols:
        while v:
            i = v.bit_length()
            if i not in piv:
                piv[i] = v
                break
            v ^= piv[i]
    return len(piv)


def table(n, fun):
    return sum((fun(x)&1) << x for x in range(1<<n))


def linear(t, x):
    return sum((((w&x).bit_count()&1) << i) for i,w in enumerate(t))


def monomials(n,d):
    return [table(n,lambda x,m=sum(1<<i for i in b): x&m==m)
            for k in range(d+1) for b in combinations(range(n),k)]


def annihilators():
    tested = 0
    for pairs in range(1,5):
        for radicals in (0,1):
            n = 2*pairs+radicals
            full = (1 << (1<<n))-1
            for bias in (0,1):
                def q(x):
                    return (sum(x>>(2*i)&x>>(2*i+1)&1 for i in range(pairs)) ^
                            (x >> (n-1) if radicals else 0) ^ bias) & 1
                Q = table(n,q)
                for degree in range(min(4,pairs)):
                    pols = monomials(n,degree)
                    expected = len(pols)-rank([v&Q for v in pols])
                    actual = rank([v & (Q^full) for v in monomials(n,degree-2)])
                    assert actual==expected
                    tested+=1
    return tested


def anf(t,n):
    a=t.copy()
    for i in range(n):
        for x in range(1<<n):
            if x>>i&1:
                a[x]^=a[x^(1<<i)]
    return a


def degree(t,n):
    return max((x.bit_count() for x,c in enumerate(anf(t,n)) if c),default=0)


def polar_row(t,n,j):
    return sum(((t[0]^t[1<<j]^t[1<<i]^t[(1<<i)^(1<<j)]) << i) for i in range(n))


def output_plane(t,rows):
    d = {}
    for i,y in enumerate(t):
        key = linear(rows,i)
        if key in d:
            assert d[key]==y
        d[key]=y
    return d


def test_high(rng):
    count=0
    for n in (8,9,10):
        for _ in range(12):
            u=rng.randrange(1<<n)
            a=rng.randrange(1<<n)
            k=rng.randrange(2)
            q=lambda x: ((sum((x>>(2*i)&1)*(x>>(2*i+1)&1) for i in range(4)) ^
                          (x&u).bit_count())&1)
            ell=lambda x: ((x&a).bit_count()^k)&1
            # L+M=1. In the new coordinates F+G+1=Q and F cancels on Q=0.
            for x in range(1<<n):
                f=1^((1^q(x))*ell(x))
                g=1^((1^q(x))*(1^ell(x)))
                assert f*g==q(x) and (f^g^1)==q(x)
                assert (q(x),f^1^ell(x))!=(0,1)
            count+=1
    return count


def test_product(rng):
    tested = first = second = 0
    for n in (4,6,8):
        for _ in range(24):
            t=[rng.randrange(1,1<<n) for j in range(3)]
            # Arrange the two quadratic polars separately on the lateral selector slices.
            def pair(z,x):
                a,b,c=(v&x for v in t)
                a,b,c=(y.bit_count()&1 for y in (a,b,c))
                if z==3: return 3
                if z==2: return a*b | ((1^a)<<1)
                if z==1: return a | (((1^a)*c)<<1)
                return a*b | (((1^a)*c)<<1)
            slices=[[pair(z,x) for x in range(1<<n)] for z in range(4)]
            assert degree([slices[z][x] for x in range(1<<n) for z in range(4)],n+2)<=3
            holes=[(z,c) for z in range(3) for c in range(3) if c not in slices[z]]
            if holes:
                z,c=holes[0]
                target=[c if i in (3,z) else 3 for i in range(4)]
                assert degree(target,2)<=1 and all(target[i] not in slices[i] for i in range(4))
                first+=1
            else:
                normals=[]
                for z in (1,2):
                    rows=[polar_row([(v>>j)&1 for v in slices[z]],n,k) for j in (0,1) for k in range(n)]
                    assert rank(rows)<=4
                    normals+=rows
                assert rank(normals)<=8
                for sl in slices:output_plane(sl,normals)
                second+=1
            tested+=1
    return tested,first,second


def test_rank_four(rng):
    cases=0
    for flip,dim in ((0,5),(1,1)):
        Q=table(4,lambda x: ((x&3)==3)^((x>>2)==3)^flip)
        code=monomials(4,2)
        assert len(code)-rank([x&Q for x in code])==dim
    for _ in range(12):
        n=8
        q=lambda z: (z&1)*(z>>1&1)^(z>>2&1)*(z>>3&1)
        # Q+1 is zero exactly on Q=1, so both residual slopes vanish there.
        masks=[rng.randrange(1<<n),rng.randrange(1<<n)]
        for c in (0,1):
            f=lambda z,x: 3 if q(z)^c else ((x&masks[0]).bit_count()&1)
            slopes=[]
            for z in range(16):
                vals=[f(z,x) for x in range(1<<n)]
                assert degree(vals,n)<=1
                cur=[sum((((vals[1<<i]^vals[0])>>j)&1)<<i for i in range(n)) for j in (0,1)]
                assert rank(cur)<=1
                slopes+=cur
            assert rank(slopes)<=5
            for z in range(16):
                output_plane([f(z,x) for x in range(1<<n)],slopes)
            cases+=1
    return cases


def five_input():
    slices=[(2,0,1,1,0,0,0,2),(2,0,1,0,2,1,0,0),(0,1,2,2,2,0,2,1),(3,)*8]
    f=[slices[x&3][x>>2] for x in range(32)]
    assert degree(f,5)==3 and all((y==3)==(x&3==3) for x,y in enumerate(f))
    dirs=[(a,b) for a,b in combinations(range(1,32),2) if b<a^b]
    assert len(dirs)==155
    planes=[]
    for a,b in dirs:
        deriv=set()
        for x in range(32):
            d=x^a^b
            if x>min(x^a,x^b,d): continue
            if f[x]^f[x^a]^f[x^b]^f[d]:continue
            planes.append((x,a,b))
            deriv.add((f[x]^f[x^a],f[x]^f[x^b]))
        assert any(all(not (c^e) or not (d^h) or (c^e)==(d^h) for c,d in deriv)
                   for e,h in product(range(4),repeat=2))
    assert len(planes)==312
    sections={}
    for a,b in product(range(32),repeat=2):
        g=[y^linear((a,b),x) for x,y in enumerate(f)]
        for x,u,v in planes:
            xs=(x,x^u,x^v,x^u^v)
            if len({g[j] for j in xs})==4:
                ss=[next(j for j in xs if g[j]==i) for i in range(4)]
                assert ss[0]^ss[1]^ss[2]^ss[3]==0
                sections[a,b]=ss
                break
        else:raise AssertionError((a,b))
    rng=Random(30540)
    count=0
    for t in (1,2,3,5,12):
        for _ in range(5):
            # Keep RHS vector and two row masks per site. At each substitution maintain
            # affine lifts of removed sites and apply them in reverse once tails are known.
            rows=[rng.randrange(1<<(5*t)) for _ in range(2*t)]
            rhs=[rng.randrange(4) for _ in range(t)]
            saved=(rows[:],rhs[:])
            history=[]
            while rows:
                a,b=rows[:2]
                s=sections[a&31,b&31]
                right=rhs[0]
                off=s[right]
                v0=s[right^1]^off
                v1=s[right^2]^off
                a>>=5; b>>=5
                history.append((off,v0,v1,a,b))
                rows=rows[2:]
                rhs=rhs[1:]
                for i,g in enumerate(rows):
                    z0=g&31
                    rhs[i//2]^=((z0&off).bit_count()%2)<<(i%2)
                    rows[i]=(g>>5) ^ (a if (z0&v0).bit_count()%2 else 0) ^ (b if (z0&v1).bit_count()%2 else 0)
            w=0
            for off,v0,v1,a,b in reversed(history):
                first=off^(v0 if (w&a).bit_count()%2 else 0)^(v1 if (w&b).bit_count()%2 else 0)
                w=(w<<5)|first
            old,targets=saved
            assert all(f[(w>>(5*i))&31]^linear(old[2*i:2*i+2],w)==targets[i] for i in range(t))
            count+=1
    return len(dirs),len(planes),len(sections),count


if __name__=='__main__':
    rng=Random(99213)
    print('annihilator dimensions',annihilators())
    print('high-rank one-copy holes',test_high(rng))
    print('four-slice checks (total, holes, compressed)',test_product(rng))
    print('rank-four slope compression',test_rank_four(rng))
    print('five-input free planes, affine candidates, sections, coupled witnesses',five_input())
