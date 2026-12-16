"""Two public arrays with a prescribed even rank on independent columns.

The formula is built without a witness. Branch choices use no private
chart. The optional added names are constants, copies and XORs only.
All positions and signs in this file are one-based except bit indices.
"""
from itertools import combinations
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, parity
from reading_a_parity_without_an_anchored_public_word import compressed, upper, chart
from decoding_two_public_words_from_an_affine_space_of_odd_moments import basis
from recovering_a_witness_from_an_unsigned_public_duration import ok, support
from testing_public_exchange_directions_after_hidden_gates import unique


def width(m,b):
    return Alphabet((2**(m-1).bit_length()*b-1).bit_length())


def bank(m,b):
    """AGHP construction 3. Every repeated nonzero mask has a fresh path."""
    field=width(m,b)
    assert 1<=b<=m
    for j in range(0,m,b):
        for u in range(field.q):
            powers=[field.power(u,i) for i in range(min(m-j,b))]
            for a in range(field.q):
                ids=tuple(j+i for i,v in enumerate(powers) if parity(a&v))
                if ids:
                    yield ids


class Pair:
    def __init__(self,n,rows,m,k,h,ell,R,polynomials,field):
        self.n=n
        self.m=m
        self.k=k
        self.h=h
        self.ell=ell
        self.R=R
        self.polynomials=polynomials
        self.field=field
        self.tags={p:n+1+i for i,p in enumerate(upper(m))}
        self.last=n+len(self.tags)
        self.rows=list(rows)
        self.ops={}
        self.early={}
        self.layout={}
        self.touch={}
        self.masks={}
        self.out=[]
        assert n>=3 and h>=0 and 1<=k and 1<=ell<field.degree
        assert len(R)==(h+1)*field.degree
        assert len(polynomials)==k*m

        # Every early position reads a prefix of just one row, even
        # when a selected coefficient is zero.
        for j,a in enumerate(R):
            v=self.constant(a&1)
            self.early[v]=j
            for i in range(1,n+1):
                v=self.add(v,i) if a>>i&1 else self.copy(v)
                self.early[v]=j
            self.out.append(v)
        self.addr=[self.total(self.out[j:j+h+1]) for j in range(0,len(R),h+1)]
        V,W=self.latent()
        self.V=V
        self.W=W

        def gram(U,i,j):
            return self.total(U[i] if i==j else
                              [self.times(a,b) for a,b in zip(U[i],U[j])])

        base={}
        delta={}
        for p,t in self.tags.items():
            start=self.last
            a=base[p]=gram(V,*p)
            d=delta[p]=self.add(a,gram(W,*p))
            self.rows.extend([(d,-t,a),(d,t,-a)])
            self.mark(start,set(p))
            self.touch[t]=frozenset(p)
        self.base=base
        self.delta=delta
        for p,q in combinations(self.tags,2):
            start=self.last
            s,t=self.tags[p],self.tags[q]
            c=self.add(base[p],base[q])
            e=self.times(delta[p],delta[q])
            for z,u in ((-c,-t),(c,t)):
                f=self.times(e,z)
                g=f if set(p)&set(q) else self.times(e,z)
                self.rows.extend([(-f,s,u),(-g,-s,-u)])
            self.mark(start,set(p)|set(q))
        self.aliases(n,len(self.tags))
        self.core=self.last
        assert set(self.ops).isdisjoint(self.tags.values())
        assert len(self.ops)+n+len(self.tags)==self.last

    def value(self,coeff):
        field=self.field
        z=[self.constant((coeff[-1]>>a)&1) for a in range(field.degree)]
        for c in reversed(coeff[:-1]):
            bins=[[] for _ in z]
            for u,a in enumerate(z):
                for v,b in enumerate(self.addr):
                    prod=self.times(a,b)
                    for t in support(field.mul(1<<u,1<<v)):
                        bins[t].append(prod)
            z=[self.total(xs) for xs in bins]
            z=[-t if c>>a&1 else t for a,t in enumerate(z)]
        return z

    def latent(self):
        m,k,ell,polynomials=self.m,self.k,self.ell,self.polynomials
        V=[]
        W=[]
        for i in range(m):
            start=self.last
            vrow=[]
            wrow=[]
            for r in range(k):
                coeff=polynomials[k*i+r]
                z=self.value(coeff)
                d=z[1]
                for a in z[2:ell+1]:
                    d=self.times(d,a)
                vrow.append(z[0])
                wrow.append(self.add(z[0],d))
            V.append(vrow)
            W.append(wrow)
            self.mark(start,{i})
        return V,W

    def mark(self,start,vertices):
        for v in range(start+1,self.last+1):
            self.touch[v]=frozenset(vertices)

    def aliases(self,start,skip):
        for i in range(1 if skip else start+1,self.last+1):
            if skip and start<i<=start+skip:
                continue
            j=self.copy(i)
            if i in self.early:
                self.early[j]=self.early[i]
            if i in self.touch:
                self.touch[j]=self.touch[i]
            if i in self.masks:
                self.masks[j]=self.masks[i]

    def extend(self,b):
        assert self.core==self.last
        self.attach(b,bank(self.m,b))

    def attach(self,b,paths):
        assert self.core==self.last
        for ids in paths:
            v=self.constant(0)
            a=0
            for i in ids:
                v=self.add(v,self.tags[i,i])
                a|=1<<i
                self.masks[v]=a
            self.layout[v]=a
        self.aliases(self.core,0)
        assert all(v.bit_count()<=b for v in self.masks.values())

    def wire(self,op,*args):
        self.last+=1
        self.ops[self.last]=(op,args)
        return self.last

    def binary(self,a,b):
        t=next(i for i in range(1,4) if i not in (abs(a),abs(b)))
        self.rows.extend([(a,b,t),(a,b,-t)])

    def constant(self,value):
        c=self.wire("fix",value)
        for i in (1,-1):
            for j in (2,-2):
                self.rows.append((c if value else -c,i,j))
        return c

    def copy(self,a):
        c=self.wire("copy",a)
        self.binary(a,-c)
        self.binary(-a,c)
        return c

    def add(self,a,b):
        c=self.wire("xor",a,b)
        self.rows.extend([(a,b,-c),(-a,-b,-c),(-a,b,c),(a,-b,c)])
        return c

    def times(self,a,b):
        c=self.wire("and",a,b)
        self.rows.append((-a,-b,c))
        self.binary(-c,a)
        self.binary(-c,b)
        return c

    def total(self,items):
        z=items[0]
        for a in items[1:]:
            z=self.add(z,a)
        return z

    def full(self):
        assert all(len(set(map(abs,c)))==len(c)==3 for c in self.rows)
        return self.last,self.rows

    def raw(self,x):
        return sum(parity(a&((x<<1)|1))<<i for i,a in enumerate(self.R))

    def pair(self,x,raw=None):
        """Raw substitutes affect the downstream gates. During a hybrid
        every observed mask row including its copies keeps its real value.
        """
        assert 0<=x<1<<self.n
        replace={} if raw is None else {t:raw>>j&1 for j,t in enumerate(self.out)}
        bits=[0]+[int(x>>j&1) for j in range(self.n)]+[0]*(self.last-self.n)

        def read(t):
            return bits[abs(t)]^(t<0)

        def run(t):
            if t in replace:
                bits[t]=replace[t]
                return
            op,args=self.ops[t]
            if op=="fix":
                r=args[0]
            elif op=="copy":
                r=read(args[0])
            elif op=="xor":
                r=read(args[0])^read(args[1])
            else:
                assert op=="and"
                r=read(args[0])&read(args[1])
            bits[t]=int(r)

        for t in self.ops:
            if t<=self.core:
                run(t)
        result=[]
        for b in (0,1):
            for p,t in self.tags.items():
                bits[t]=read(self.base[p])^(b&read(self.delta[p]))
            for t in range(self.core+1,self.last+1):
                run(t)
            result.append(int(''.join(map(str,reversed(bits[1:]))),2))
        return tuple(result)

    def direct(self,raw):
        a=sum(parity((raw>>(i*(self.h+1)))&((2<<self.h)-1))<<i
              for i in range(self.field.degree))
        v=[]
        w=[]
        for i in range(self.m):
            u=d=0
            for j in range(self.k):
                z=0
                for c in reversed(self.polynomials[self.k*i+j]):
                    z=self.field.mul(z,a)^c
                u|=(z&1)<<j
                d|=(int((z>>1)&((1<<self.ell)-1)==(1<<self.ell)-1))<<j
            v.append(u)
            w.append(u^d)
        return v,w


def test(n,m,k,h,ell,degree,terms,rng,need=True):
    assert n==8 and 2*k<=m
    field=Alphabet(degree)
    while True:
        R=[rng.getrandbits(n+1) for _ in range(field.degree*(h+1))]
        polys=[[rng.getrandbits(field.degree) for _ in range(terms)] for _ in range(k*m)]
        F=Pair(n,unique(),m,k,h,ell,R,polys,field)
        v,w=F.direct(F.raw(85))
        if not need or len(basis([a+(b<<k) for a,b in zip(v,w)]))==2*k:
            break
    return F


def check(F,rng):
    n,rows=F.full()
    u,v=F.direct(F.raw(85))[:2]
    X,Y=F.pair(85)
    assert F.pair(85,F.raw(85))==(X,Y)
    assert ok(rows,X) and ok(rows,Y)
    first,second=[compressed(F.tags,F.m,t) for t in (X,Y)]
    for i,row in enumerate(first):
        assert row==sum(parity(u[i]&u[j])<<j for j in range(F.m))
        assert second[i]==sum(parity(v[i]&v[j])<<j for j in range(F.m))
    assert len(basis([a^b for a,b in zip(first,second)]))==2*F.k
    cols,H=rename(n,rows,rng)
    A,B=(relabel(x,cols) for x in (X,Y))
    assert ok(H,A) and ok(H,B)
    m,entry=chart(n,H)
    assert m==F.m and set(entry.values())=={abs(cols[t]) for t in F.tags.values()}
    assert all(len(vertices)<=4 for vertices in F.touch.values())
    return n,H,cols,A,B


if __name__=="__main__":
    rng=Random(51863)
    for m,k in [(4,1),(6,2),(8,3)]:
        F=test(8,m,k,2,2,4,3,rng)
        for b in [0,2]:
            if b:
                F.extend(b)
            n,H,cols,A,B=check(F,rng)
            print("rank",2*k,"side",m,"bank",b,"names",n,"rows",len(H),flush=True)
