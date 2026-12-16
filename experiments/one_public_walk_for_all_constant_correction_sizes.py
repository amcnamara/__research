"""A fixed public layout with an unused share row at any fixed probe count.

All randomness is in the printed coefficients, chosen before compilation.
The raw wire test also visits the shares of the output and its XOR prefixes.
"""
from itertools import combinations,product
from math import comb
from random import Random

from hidden_symmetric_words_on_a_public_noise_table import (
    Alphabet,Pair,parity,unique,
)
from reading_a_parity_without_an_anchored_public_word import bit


def dim(m):
    assert m>=4 and m&-m==m
    return m.bit_length()-1


def xor_sum(bits):
    return sum(bits)%2


def packed(bits):
    return sum(int(x)<<i for i,x in enumerate(bits))


def pair_count(m):
    rows=2*(1+dim(m))+1
    return rows*dim(m)+m*(dim(m)-1)*comb(rows,2)


def product_shares(a,b,pads,xor,times,enter):
    n=len(a)
    cross={}
    for i,j in combinations(range(n),2):
        enter(i,j)
        z=cross[i,j]=next(pads)
        cross[j,i]=xor(xor(z,times(a[i],b[j])),times(a[j],b[i]))
    c=[]
    for i in range(n):
        enter(i)
        s=times(a[i],b[i])
        for j in range(n):
            if j!=i:
                s=xor(s,cross[i,j])
        c.append(s)
    return c


class Schedule:
    """A fixed number of even slots with arbitrary dyadic mass.
    The alphabet can be superpolynomial. No scan of that alphabet.
    """
    def __init__(self,q,limits):
        self.q=q
        self.limits=tuple(limits)
        assert q>0 and q&-q==q and limits[0]==q
        assert all(0<=y<=x for x,y in zip(limits,limits[1:]))
        self.steps=2*len(limits)

    def __getitem__(self,j):
        assert 0<=j<self.q
        return 2*sum(j<u for u in self.limits)

    def flags(self,F,selector):
        assert self.q==1<<len(selector)
        out=[]
        for limit in self.limits:
            less=F.constant(0)
            for j,x in enumerate(selector+[F.constant(0)]):
                y=F.constant(limit>>j&1)
                first=F.times(-x,y)
                tie=-F.add(x,y)
                less=F.add(first,F.times(tie,less))
            out.extend((less,less))
        return out


class Protected(Pair):
    def __init__(self,n,rows,m,R,polynomials,field,modes):
        if isinstance(modes,Schedule):
            assert field.q==modes.q
            self.modes=modes
            self.steps=modes.steps
        else:
            self.modes=tuple(modes)
            assert len(modes)==field.q and all(r>=2 and r%2==0 for r in modes)
            self.steps=max(modes)
        self.extra=polynomials[m:]
        self.width=2*(dim(m)+1)+1
        self.rows_used={}
        self.used=()
        self.access=[]
        self.decoded=[]
        assert len(self.extra)==1+pair_count(m)*self.steps
        super().__init__(n,rows,m,1,dim(m)+1,1,R,polynomials[:m],field)

    def enter(self,*indices):
        self.used=tuple(indices)

    def wire(self,op,*args):
        k=super().wire(op,*args)
        if self.used:
            self.rows_used[k]=frozenset(self.used)
        elif op=="copy" and abs(args[0]) in self.rows_used:
            self.rows_used[k]=self.rows_used[abs(args[0])]
        return k

    def latent(self):
        m=self.m
        d=dim(m)
        h=self.width
        stream=iter(self.extra)
        selector=self.value(next(stream))

        def same(bits,j):
            row=[a if j>>i&1 else -a for i,a in enumerate(bits)]
            r=row[0]
            for s in row[1:]:
                r=self.times(r,s)
            return r

        if isinstance(self.modes,Schedule):
            flags=self.modes.flags(self,selector)
        else:
            levels=[same(selector,i) for i in range(self.field.q)]
            flags=[self.total([s for s,r in zip(levels,self.modes) if t<r])
                   for t in range(self.steps)]
        flips=[[] for _ in range(m)]
        for enable in flags:
            records=[]

            def random_bit(*ids):
                self.enter(*ids)
                x=self.value(next(stream))[0]
                records.append((x,ids))
                return x

            secret=[[random_bit(i) for i in range(h)] for _ in range(d)]
            self.access.append(records)
            seen=[]
            for u in range(m):
                a=None
                for i in range(d):
                    b=secret[i].copy()
                    if not (u>>i)&1:
                        b[0]=-b[0]
                    if a is None:
                        a=b
                    else:
                        pads=(random_bit(i,j) for i,j in combinations(range(h),2))
                        a=product_shares(a,b,pads,self.add,self.times,self.enter)
                self.enter()
                start=self.last
                z=self.total(a)
                seen.append(z)
                flips[u].append(self.times(z,enable))
                self.mark(start,{u})
            self.decoded.append(seen)
        assert next(stream,None) is None
        V=[]
        W=[]
        for u,p in enumerate(self.polynomials):
            start=self.last
            y=self.value(p)[0]
            V.append([y])
            W.append([self.add(y,self.total(flips[u]))])
            self.mark(start,{u})
        return V,W

    def direct(self,raw,positions=False):
        mask=(1<<(self.h+1))-1
        addr=packed(parity(raw>>(i*(self.h+1))&mask) for i in range(self.field.degree))

        def get(poly):
            v=0
            for a in reversed(poly):
                v=self.field.mul(v,addr)^a
            return v
        r=self.modes[get(self.extra[0])]
        steps=[]
        for t in range(self.steps):
            f=1+t*pair_count(self.m)
            steps.append(packed(xor_sum(get(self.extra[f+i*self.width+j])&1
                                        for j in range(self.width))
                                for i in range(dim(self.m))))
        if positions:
            return steps
        v=[get(p)&1 for p in self.polynomials]
        w=v.copy()
        for i in steps[:r]:
            w[i]^=1
        return v,w,r


def translate(a,b,pads,i,jump):
    """Change just row i in both arguments. Hold every other row's
    incoming directed mask fixed. Applying the rule twice restores it."""
    n=len(a)
    c=a.copy()
    d=b.copy()
    c[i]^=jump&1
    d[i]^=jump>>1
    out=[]
    for (u,v),z in zip(combinations(range(n),2),pads,strict=True):
        if u==i:
            z^=a[u]*b[v]^a[v]*b[u]^c[u]*d[v]^c[v]*d[u]
        out.append(z)
    return c,d,out


def literal_move(m,raw,i,delta):
    """Bijection on raw bits carrying one walk position to a given translate."""
    n=2*(dim(m)+1)+1
    r=dim(m)
    block=comb(n,2)
    x=[raw[j*n:(j+1)*n] for j in range(r)]
    y=[s.copy() for s in x]
    for j in range(r):
        y[j][i]^=delta>>j&1
    new=sum(y,[])
    xor=lambda a,b:a^b
    times=lambda a,b:a&b
    def calc(a,b,p):
        return product_shares(a,b,iter(p),xor,times,lambda *args:None)

    for u in range(m):
        a=c=None
        for j in range(r):
            b=x[j].copy()
            d=y[j].copy()
            b[0]^=1^(u>>j&1)
            d[0]^=1^(u>>j&1)
            if j==0:
                a,c=b,d
            else:
                p=raw[len(new):len(new)+block]
                jump=(a[i]^c[i])|((b[i]^d[i])<<1)
                C,D,q=translate(a,b,p,i,jump)
                assert (C,D)==(c,d)
                new.extend(q)
                a,c=calc(a,b,p),calc(c,d,q)
                assert all(a[t]==c[t] for t in range(n) if t!=i)
    assert len(new)==len(raw)
    return new


def get_protected(seed=722):
    rng=Random(seed)
    m=8
    field=Alphabet(2)
    modes=[2]*field.q
    R=[rng.getrandbits(9) for _ in range((dim(m)+2)*field.degree)]
    while True:
        n=m+1+max(modes)*pair_count(m)
        p=[[rng.getrandbits(field.degree) for _ in range(2)] for _ in range(n)]
        F=Protected(m,unique(),m,R,p,field,modes)
        x,y,_=F.direct(F.raw(85))
        if x!=y and 0 not in (sum(x),sum(y)):
            return F


def satisfied(rows,x,y):
    # Two bits of truth per literal. The second half is indexed from
    # the end so that a negative literal is its own address.
    n=max(x.bit_length(),y.bit_length())
    n=max(n,max(max(map(abs,r)) for r in rows))
    flags=[0]*(2*n+1)
    u=x.to_bytes((n+7)//8,'little')
    v=y.to_bytes((n+7)//8,'little')
    for j in range(n):
        a=(u[j>>3]>>(j&7))&1
        b=(v[j>>3]>>(j&7))&1
        flags[j+1]=a+2*b
        flags[-j-1]=flags[j+1]^3
    return all(flags[a]|flags[b]|flags[c]==3 for a,b,c in rows)


def test_moves():
    F=get_protected()
    n,H=F.full()
    r=F.raw(85)
    X,Y=F.pair(85)
    assert satisfied(H,X,Y)
    for t,u in enumerate(F.direct(r,True)):
        assert [i for i,v in enumerate(F.decoded[t]) if bit(v)&X]==[u]
    word=X.to_bytes((n+7)//8,'little')
    def at(v):
        z=abs(v)-1
        return (word[z>>3]>>(z&7)&1)^(v<0)
    # Two independent input slots. Test each translated row and every
    # new position on the full deterministic proper gate layout.
    runs=0
    for t in range(2):
        old=F.direct(r,True)[t]
        raw=[at(v) for v,ids in F.access[t]]
        assert len(raw)==pair_count(F.m)
        for i,delta in product(range(F.width),range(1,F.m)):
            new=literal_move(F.m,raw,i,delta)
            assert literal_move(F.m,new,i,delta)==raw
            polynomials=[a.copy() for a in F.polynomials+F.extra]
            base=F.m+1+t*len(raw)
            for k,(a,b) in enumerate(zip(raw,new)):
                polynomials[base+k][0]^=a^b
            G=Protected(F.n,unique(),F.m,F.R,polynomials,F.field,F.modes)
            xx,yy=G.pair(85)
            assert satisfied(G.rows,xx,yy)
            assert G.direct(r,True)[t]==old^delta
            assert G.rows_used==F.rows_used and G.last==n
            allowed={old,old^delta}
            for key in (X^xx,Y^yy):
                while key:
                    a=key&-key
                    j=a.bit_length()
                    assert i in F.rows_used.get(j,()) or allowed.intersection(F.touch[j])
                    key^=a
            runs+=1
    print("translated",n,len(H),len(F.rows_used),len(F.touch),runs,flush=True)


def local():
    n=3
    count=0
    for v in range(1<<9):
        a=[v>>i&1 for i in range(n)]
        b=[v>>(i+n)&1 for i in range(n)]
        z=[v>>(i+2*n)&1 for i in range(n)]
        def trace(a,b,z):
            w={}
            for (i,j),t in zip(combinations(range(n),2),z):
                w[i,j]=t
                w[j,i]=t^a[i]*b[j]^a[j]*b[i]
            s=[[a[i]*b[i]] for i in range(n)]
            for i in range(n):
                for j in range(n):
                    if i!=j:
                        s[i].append(s[i][-1]^w[i,j])
            assert xor_sum(t[-1] for t in s)==xor_sum(a)&xor_sum(b)
            return w,s
        w,s=trace(a,b,z)
        for i,jump in product(range(n),range(1,4)):
            c,d,p=translate(a,b,z,i,jump)
            assert translate(c,d,p,i,jump)==(a,b,z)
            y,t=trace(c,d,p)
            for j in range(n):
                if i!=j:
                    assert s[j]==t[j] and w[j,i]==y[j,i]
            count+=1
    print("local",count,flush=True)


if __name__=="__main__":
    local()
    test_moves()
