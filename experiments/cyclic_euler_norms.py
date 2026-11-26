"""Check the sparse binary cyclic compiler, its Frobenius norm and Cauchy slices."""
from itertools import product
from math import prod


def primes():
    n=2
    while True:
        if all(n%d for d in range(2, int(n**0.5)+1)):
            yield n
        n+=1


def order(r):
    a=2%r
    d=1
    while a!=1:
        a=2*a%r
        d+=1
    return d


def bits(poly):
    while poly:
        one=poly & -poly
        yield one.bit_length()-1
        poly ^= one


def addexps(exps):
    value=0
    for e in exps:
        value ^= 1<<e
    return value


def shift(f,s,n):
    s%=n
    return ((f<<s) & ((1<<n)-1)) | (f>>(n-s))


def times(f,g,n):
    if f.bit_count()>g.bit_count():
        f,g=g,f
    value=0
    for s in bits(f):
        value ^= shift(g,s,n)
    return value


def frob(f,n):
    return addexps(2*i%n for i in bits(f))


def gcdbin(a,b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a,b=b,a
    return a


def compile_cyclic(n,clauses):
    ps=[]
    for z in primes():
        if z%8==7:
            ps.append(z)
            if len(ps)==n:
                break
    m=n+len(clauses)
    r=next(z for z in primes() if z>2 and z not in ps and order(z)>=m)
    d=order(r)
    N=prod(ps)*r
    eq=[]; word=[]
    for p in ps:
        u=N//p
        qres=sorted({(i*i)%p for i in range(1,p)})
        eq.append(addexps(u*i for i in range(p)))
        word.append(addexps(u*i for i in qres))
    bad=list(eq)
    for clause in clauses:
        poly=1
        for literal in clause:
            poly=times(poly,word[abs(literal)-1] ^ int(literal>0),N)
        bad.append(poly)
    E=addexps((N//r)*i for i in range(r))
    flag=0
    for i,vi in enumerate(bad):
        flag ^= shift(vi,(N//r)*i,N)
    f=E ^ times(E^1,flag,N)
    return f,N,d,(r-1)*prod((p-1)//2 for p in ps)


def test_formulas():
    cases=norms=linear=0
    for n in (1,2,3):
        lits=tuple(x for i in range(1,n+1) for x in (i,-i))
        # Duplicate the clause in a few cases to exercise parity cancellation of taps.
        caseset=[[],[()],[(1,),(-1,)]]+ [[(a,), (b,)] for a in lits for b in lits]
        caseset += [[(a,b)] for a,b in product(lits,repeat=2)]
        caseset += [[(a,b),(b,a)] for a,b in product(lits,repeat=2)]
        if n==3:
            caseset=[[(1,-2,3)],[(-1,-2,-3),(1,2,3)],[(1,),(-1,),(1,2,3)]]
        for i,clauses in enumerate(caseset):
            f,N,d,scale=compile_cyclic(n,clauses)
            sat=sum(all(any(bool(w&(1<<(abs(v)-1)))==(v>0) for v in c) for c in clauses)
                    for w in range(1<<n))
            gcd=gcdbin(f,(1<<N)|1)
            assert gcd.bit_length()-1==scale*sat
            if N<=50:
                pivots={}
                for col in range(N):
                    v=shift(f,col,N)
                    while v and v.bit_length() in pivots:
                        v ^= pivots[v.bit_length()]
                    if v: pivots[v.bit_length()]=v
                assert N-len(pivots)==scale*sat
                linear+=1
            if n<3 and (i<4 or i%11==0):
                conjugate=f; norm=1
                for _ in range(d):
                    norm=times(norm,conjugate,N)
                    conjugate=frob(conjugate,N)
                assert conjugate==f
                assert frob(norm,N)==norm
                assert (norm==1)==(sat==0)
                assert gcdbin(norm,(1<<N)|1)==gcd
                norms+=1
            cases+=1
    return cases,norms,linear


class Field:
    def __init__(self,mod):
        self.mod=mod
        self.q=1<<(mod.bit_length()-1)

    def mul(self,a,b):
        c=0
        while b:
            if b&1:c ^= a
            a <<= 1
            if a&self.q:a ^= self.mod
            b >>= 1
        return c

    def inv(self,x):
        assert x
        a=x; e=self.q-2; res=1
        while e:
            if e&1:res=self.mul(res,a)
            a=self.mul(a,a)
            e >>= 1
        return res

    def rank(self,mat):
        m=[row[:] for row in mat]
        h=0
        for i in range(len(m[0])):
            p=next((j for j in range(h,len(m)) if m[j][i]),None)
            if p is None:continue
            m[p],m[h]=m[h],m[p]
            scale=self.inv(m[h][i])
            m[h]=[self.mul(x,scale) for x in m[h]]
            for j in range(h+1,len(m)):
                c=m[j][i]
                if c:
                    m[j]=[v^self.mul(c,u) for v,u in zip(m[j],m[h])]
            h+=1
        return h


def test_cauchy():
    # Phi_19 is irreducible in characteristic two, since ord_19(2)=18.
    assert order(19)==18
    field=Field((1<<19)-1)
    tests=0
    for n in range(2,9):
        for t in range(1,n):
            # 1 plus the disjoint row / column spans of gamma,...,gamma^n.
            mat=[[field.inv(1^(x<<1)^(y<<(1+t))) for y in range(2**(n-t))]
                 for x in range(2**t)]
            assert field.rank(mat)==2**min(t,n-t)
            tests+=1
    return tests


if __name__=='__main__':
    cases,norms,linear=test_formulas()
    print(f"{cases} actual binary gcd/nullity tests; {linear} explicit circulant ranks; {norms} full products of Frobenius "
          f"shifts; {test_cauchy()} reciprocal flattening ranks")
