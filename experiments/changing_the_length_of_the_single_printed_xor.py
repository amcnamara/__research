"""Finite signed comparison using the same public formula and gate budget.

Power-of-two sides. For the small controls all admissible removal sets
are printed. At larger widths use the coupled small-bias sampler.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations,product
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut
from adding_binary_indicators_before_choosing_the_public_bit import shorten
from a_two_position_correction_on_the_printed_diagonal_bank import diagonal_paths
from hidden_symmetric_words_on_a_public_noise_table import Alphabet,check,test,parity
from hiding_the_positions_of_an_even_walk_in_a_public_array import sample
from reading_a_parity_without_an_anchored_public_word import bit
from the_noise_exponents_of_a_short_printed_parity import gain,upper


class Density:
    def __init__(self,m,b,beta,precision):
        assert m&-m==m and 0<beta<1 and beta.denominator&-beta.denominator==beta.denominator
        self.m=m
        self.b=b
        self.moves=list(upper(m,beta))
        self.width=max(w.denominator for w,_,_ in self.moves).bit_length()-1
        self.d=beta.denominator.bit_length()
        self.threshold=int(2**self.d*beta/2)
        # Exact product law for the pilots. The larger constructor takes
        # a fixed precision exponent chosen with the separation target.
        self.field=Alphabet((precision+1)*m.bit_length()) if m>8 else None

    def labels(self,seed):
        if self.field is None:
            return [(seed>>(i*self.d))%2**self.d for i in range(self.m)]
        F=self.field
        out=[0]*self.m
        for j in range(self.d):
            a,y=seed%F.q,(seed//F.q)%F.q
            seed//=F.q**2
            x=1
            for i in range(self.m):
                out[i]|=parity(y&x)<<j
                x=F.mul(x,a)
        return out

    def seedwidth(self):
        return self.m*self.d if self.field is None else 2*self.field.degree*self.d

    def paths(self):
        if self.field is None:
            for k in range(1,self.b+1):
                yield from combinations(range(self.m),k)
            return
        seen=set()
        for v in range(self.m):
            seen.add((v,))
        for seed in range(1<<self.seedwidth()):
            ys=self.labels(seed)
            R=tuple(i for i,y in enumerate(ys) if y<self.threshold)
            if 0<len(R)<=self.b:
                seen.add(R)
        yield from sorted(seen)

    def attach(self,F):
        F.attach(self.b,self.paths())
        # Mark the order using copies of one copy of each singleton.
        aliases={args[0]:v for v,(op,args) in F.ops.items() if v>F.core and op=="copy"}
        for t,mask in F.layout.items():
            if mask.bit_count()!=1:
                continue
            for _ in range(mask.bit_length()+1):
                z=F.copy(aliases[t])
                F.masks[z]=mask
        assert all(0<v.bit_count()<=self.b for v in F.masks.values())

    def select(self,rec,bits):
        diag,control,index=rec
        pick=Q(bits(self.width),1<<self.width)
        for prob,z,_ in self.moves:
            if pick<prob:
                break
            pick-=prob
        else:
            return
        ys=self.labels(bits(self.seedwidth()))
        R=sum(1<<i for i,y in enumerate(ys) if y<self.threshold)
        boundary=int((1-z)*2**self.d/2)
        S=sum(1<<i for i,y in enumerate(ys) if y<boundary)
        assert not R&~S
        if R.bit_count()>self.b:
            return
        i=bits(self.m.bit_length()-1)
        D=control[diag[i]]
        linear=sum(bit(v) for j,v in enumerate(diag) if S>>j&1)^bit(diag[i])
        if not R:
            return Cut(linear,(),0),S,R,i
        if R not in index:
            return
        return Cut(linear,(abs(D)-1,index[R]-1),8 if D>0 else 4),S,R,i


def read(n,H):
    rec=diagonal_paths(n,H)
    if rec is None:
        return
    diag,control,ends,_=rec
    neighbors=defaultdict(set)
    for a,b in shorten(H)[0]:
        neighbors[abs(a)].add(abs(b))
        neighbors[abs(b)].add(abs(a))
    ids={}
    for t,S in ends.items():
        if len(S)==1:
            if len(neighbors[t])!=1:
                return
            v,=S
            a,=neighbors[t]
            ids[v]=len(neighbors[a])-3
    if set(ids)!=set(diag) or set(ids.values())!=set(range(len(diag))):
        return
    names=sorted(diag,key=ids.get)
    index={sum(1<<ids[v] for v in S):t for t,S in ends.items()}
    return names,control,index


def choose(n,H,bits,beta=Q(17,32)):
    rec=read(n,H)
    if rec:
        m=len(rec[0])
        if m>=8 and m&-m==m:
            ans=Density(m,3*m//8,beta,10).select(rec,bits)
            if ans:
                return ans[0]
    return Cut(bits(n),(),0)


def trial(kind):
    rng=Random(7144)
    while True:
        F=sample(8,rng) if kind=="walk" else test(8,8,1,2,2,4,3,rng)
        v,w=F.direct(F.raw(85))[:2]
        D=sum((x^y)<<i for i,(x,y) in enumerate(zip(v,w)))
        if 0 in (sum(v),sum(w)) or not D:
            continue
        if kind=="walk" or D.bit_count()==1:
            break
    design=Density(8,3,Q(17,32),10)
    design.attach(F)
    n,H,cols,X,Y=check(F,rng)
    rec=read(n,H)
    diag,control,index=rec
    assert [abs(cols[F.tags[i,i]]) for i in range(8)]==diag
    assert [cols[F.delta[i,i]] for i in range(8)]==[control[t] for t in diag]
    assert index=={mask:abs(cols[t]) for t,mask in F.layout.items()}
    assert len(index)==92
    assert len(choose(n,H,rng.getrandbits).nonlinear)<=2
    for beta in (Q(17,32),Q(5,8)):
        sampler=Density(8,3,beta,10)
        active=0
        for _ in range(4096):
            hit=sampler.select(rec,rng.getrandbits)
            if hit:
                cut,S,R,i=hit
                assert cut(X)^cut(Y)==(1^parity((S^R)&D) if D>>i&1 else parity(S&D))
                active+=1
        chosen=gain(8,3,beta,D.bit_count())
        print(kind,n,len(H),beta,D,active,chosen,flush=True)
        assert chosen>0 if beta==Q(17,32) or D.bit_count()>1 else chosen<0


if __name__=="__main__":
    trial("product")
    trial("walk")
