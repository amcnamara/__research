"""Actual two-name parity correction with a bound on every added XOR.

An embedded walk changes only the private generation of the second
candidate. Every position is selected by a sum of independent shares.
The supplied signed clauses are the only observation at matching_cut.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from a_two_position_correction_on_the_printed_diagonal_bank import diagonal_paths
from adding_a_local_correction_to_a_public_parity import Cut
from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel
from decoding_two_public_words_from_an_affine_space_of_odd_moments import basis
from hidden_symmetric_words_on_a_public_noise_table import Pair,Alphabet,ok,parity,unique
from reading_a_parity_without_an_anchored_public_word import bit,compressed


class Walk(Pair):
    def __init__(self,n,rows,m,R,polynomials,field,modes):
        self.modes=modes
        self.prefixes=[]
        self.active=[]
        assert m&-m==m and 2<=m<=field.q
        assert len(modes)==field.q and all(t>=2 and t%2==0 for t in modes)
        self.extra=polynomials[m:]
        super().__init__(n,rows,m,1,2,1,R,polynomials[:m],field)

    def latent(self):
        m=self.m
        data=self.extra
        # The number of steps uses a polynomial of its own.
        sel=self.value(data[0])
        def equal(bits,i):
            row=[v if i>>j&1 else -v for j,v in enumerate(bits)]
            a=row[0]
            for v in row[1:]:
                a=self.times(a,v)
            return a
        level=[equal(sel,i) for i in range(self.field.q)]
        dim=m.bit_length()-1
        flips=[[] for _ in range(m)]
        for t in range(max(self.modes)):
            on=self.total([x for x,r in zip(level,self.modes) if t<r])
            A=self.value(data[1+2*t])[:dim]
            B=self.value(data[2+2*t])[:dim]
            left=[equal(A,i) for i in range(m)]
            right=[equal(B,i) for i in range(m)]
            # Nothing before this point combines the shares of this step.
            self.prefixes.append((left,right))
            live=[]
            for i in range(m):
                start=self.last
                cell=self.total([self.times(left[a],right[a^i]) for a in range(m)])
                y=self.times(cell,on)
                self.mark(start,{i})
                live.append(y)
                flips[i].append(y)
            self.active.append(live)
        V=[]
        W=[]
        for i,p in enumerate(self.polynomials):
            start=self.last
            a=self.value(p)[0]
            d=self.total(flips[i])
            V.append([a])
            W.append([self.add(a,d)])
            self.mark(start,{i})
        return V,W

    def direct(self,raw):
        addr=sum(parity((raw>>(3*i))&7)<<i for i in range(self.field.degree))
        def get(coeff):
            y=0
            for x in reversed(coeff):
                y=self.field.mul(y,addr)^x
            return y
        mode=self.modes[get(self.extra[0])]
        V=[get(p)&1 for p in self.polynomials]
        W=V.copy()
        for t in range(mode):
            a,b=map(get,self.extra[1+2*t:3+2*t])
            W[(a^b)&(self.m-1)]^=1
        return V,W,mode


def sample(m,rng):
    field=Alphabet(4)
    modes=[2]*4+[4]*6+[6]*6
    polys=[[rng.getrandbits(4) for _ in range(3)] for _ in range(m+1+2*max(modes))]
    R=[rng.getrandbits(9) for _ in range(12)]
    return Walk(8,unique(),m,R,polys,field,modes)


def matchings(m):
    assert m&-m==m
    for a in range(1,m):
        yield [(i,i^a) for i in range(m) if i<i^a]


def paths(m):
    """Full small orientations. Polynomial field seeds for a larger side."""
    size=m//2
    for pairs in matchings(m):
        if size<=2*m.bit_length():
            for p in product((0,1),repeat=size):
                yield tuple(a[v] for a,v in zip(pairs,p))
        else:
            field=Alphabet((2*m*m-1).bit_length())
            for x in range(field.q):
                powers=[field.power(x,i) for i in range(size)]
                for y in range(field.q):
                    yield tuple(t[parity(u&y)] for t,u in zip(pairs,powers))


def matching_cut(n,H,bits):
    rec=diagonal_paths(n,H)
    if not rec:
        return Cut(bits(n),(),0)
    diag,control,ends,_=rec
    m=len(diag)
    q=len(ends)
    if m&-m!=m or any(2*len(S)!=m for S in ends.values()):
        return Cut(bits(n),(),0)
    # One padded slot number. At most half the probability is discarded.
    j=bits((q-1).bit_length())
    if j>=q:
        return Cut(bits(n),(),0)
    t=diag[bits(m.bit_length()-1)]
    y=sorted(ends)[j]
    z=control[t]
    return Cut(bit(t)|bit(y),(abs(z)-1,y-1),8 if z>0 else 4)


def bit_at(w,j):
    return bool(w&bit(j))^(j<0)


def replay(m,rng):
    seen=Counter()
    while True:
        F=sample(m,rng)
        v,w,_=F.direct(F.raw(85))
        if len(basis([x+2*y for x,y in zip(v,w)]))==2:
            break
    for a in range(F.field.q):
        raw=sum((a>>i&1)<<(3*i) for i in range(F.field.degree))
        V,W,r=F.direct(raw)
        X,Y=F.pair(0,raw)
        assert compressed(F.tags,m,X)==[sum((v&u)<<i for i,u in enumerate(V)) for v in V]
        assert compressed(F.tags,m,Y)==[sum((v&u)<<i for i,u in enumerate(W)) for v in W]
        for j,(left,right) in enumerate(F.prefixes):
            x,=[i for i,t in enumerate(left) if bit_at(X,t)]
            y,=[i for i,t in enumerate(right) if bit_at(X,t)]
            act=[i for i,t in enumerate(F.active[j]) if bit_at(X,t)]
            assert act==([x^y] if j<r else [])
        seen[r,X==Y]+=1
    F.attach(m//2,paths(m))
    n,rows=F.full()
    cols,H=rename(n,rows,rng)
    x,y=(relabel(z,cols) for z in F.pair(85))
    assert ok(H,x) and ok(H,y)
    diag,control,ends,_=diagonal_paths(n,H)
    A={abs(cols[t]):mask for t,mask in F.layout.items()}
    assert set(A)==set(ends)
    assert all(control[abs(cols[t])]==cols[F.delta[p]]
               for p,t in F.tags.items() if p[0]==p[1])
    D=sum(int(bool(bit(cols[F.tags[i,i]])&(x^y)))<<i for i in range(m))
    for t,S in ends.items():
        assert parity(sum(bit(v) for v in S)&(x^y))==parity(A[t]&D)
        assert parity(A[t]&D)==int(bool(bit(t)&(x^y)))
    for _ in range(8):
        cut=matching_cut(n,H,rng.getrandbits)
        if cut.nonlinear:
            assert len(cut.nonlinear)==2
            a,b=cut.nonlinear
            t=next(t for t in diag if abs(control[t])==a+1)
            assert cut(x)^cut(y)==int(bool(bit(t)&(x^y)))|parity(A[b+1]&D)
    total=1<<(len(A)-1).bit_length()
    low=1
    for d in range(1,1<<m):
        s=d.bit_count()
        sig=sum(1-2*parity(d&v) for v in A.values())
        if s<m:
            assert sig*(m-1)<=len(A)*(s-1)
        phase=(m-s)*sig-s*len(A)
        gain=Fraction(-phase,2*total*m)
        assert gain>=Fraction(1,4*m)
        low=min(low,gain)
    print("walk",m,n,len(H),len(A),D,low,sorted(seen.items()),flush=True)


def leak(m,r):
    # Expose a direct membership bit on one step instead of two shares.
    # If inside S, evaluate its parity. Otherwise use a balanced half.
    S=(1<<(m//4))-1
    T=(1<<(m//2))-1
    assert (S^T).bit_count()==m//4
    good=bad=0
    for path in product(range(m),repeat=r):
        v=0
        for j in path:
            v^=1<<j
        ask=S if S>>path[0]&1 else T
        bad+=1-2*parity(v&ask)
        # Any individual share of the same index is independent of the path.
        good+=(m//4)*(1-2*parity(v&S))+(3*m//4)*(1-2*parity(v&T))
    assert Fraction(bad,m**r)==-Fraction(1,2**(r+1))
    assert Fraction(good,m**(r+1))==Fraction(1,2**(r+2))
    print("hidden/exposed",m,r,good,bad)


if __name__=="__main__":
    rng=Random(9218)
    for m in (4,8):
        replay(m,rng)
        for r in (2,4):
            leak(m,r)
