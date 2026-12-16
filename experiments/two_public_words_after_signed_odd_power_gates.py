"""A proper formula with odd moments, and a low-rank route back out.

Every extra XOR and AND is a real variable. The projected chooser uses
only the signed clauses and physical size, without a copy of the chart.
"""
from collections import defaultdict, deque
from itertools import product
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel, shorten
from finding_two_conditional_extensions_before_setting_a_public_bit import (
    Indexed, close, reaches, solve,
)
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet
from reading_a_triangular_list_of_public_two_word_differences import tree
from recovering_a_witness_from_an_unsigned_public_duration import ok, parity_gate, support


class Print:
    def __init__(self,n,clauses,t,rng):
        assert n>=3 and t>=2
        self.f=f=Alphabet(n)
        self.t=t
        self.n=n
        self.ops=[]
        rows=set(clauses)

        def gate(i,j,times=False):
            k=n+len(self.ops)+1
            assert 0<i<k and 0<j<k and i!=j
            self.ops.append((i,j,times))
            if times:
                rows.add((k,-i,-j))
                p=next(p for p in range(1,4) if p!=i and p!=j)
                for v in (i,j):
                    rows.update([(-k,v,p),(-k,v,-p)])
            else:
                rows.update(parity_gate([i,j,k],0,k))
            return k

        def add(wires):
            assert len(wires)==len(set(wires))
            if len(wires)>=2:
                z=wires[0]
                for v in wires[1:]:
                    z=gate(z,v)
                return z
            # Even an affine copy or a zero has two-input definitions.
            if wires:
                x=wires[0]
                h=1 if x!=1 else 2
                return gate(gate(x,h),h)
            return gate(gate(1,2),gate(2,1))

        def square(X):
            rows=[[] for _ in range(f.degree)]
            for i,v in enumerate(X):
                for j in support(f.mul(1<<i,1<<i)):
                    rows[j].append(v)
            return [add(row) for row in rows]

        def multiply(X,Y):
            rows=[[] for _ in range(f.degree)]
            for i,v in enumerate(X):
                for j,w in enumerate(Y):
                    z=gate(v,w,True)
                    for h in support(f.mul(1<<i,1<<j)):
                        rows[h].append(z)
            return [add(row) for row in rows]

        X=list(range(1,n+1))
        X.extend(add([]) for _ in range(f.degree-n))
        self.outputs=X.copy()
        Y=square(X)
        for _ in range(1,t):
            X=multiply(X,Y)
            self.outputs.extend(X)
        self.N=n+len(self.ops)
        assert all(len(row)==len(set(map(abs,row)))==3 for row in rows)
        self.col,self.rows=rename(self.N,sorted(rows),rng)
        self.ids=tuple(abs(self.col[i])-1 for i in self.outputs)
        assert len(self.ids)==len(set(self.ids))

    def lift(self,w):
        assert 0<=w<1<<self.n
        for k,(i,j,times) in enumerate(self.ops,self.n):
            a,b=w>>(i-1)&1,w>>(j-1)&1
            w|=(a&b if times else a^b)<<k
        return relabel(w,self.col)

    def pack(self,d):
        return sum(((d>>j)&1)<<k for k,j in enumerate(self.ids))


def strip(n,rows):
    """Drop a variable only if all assignments to its at most two
    neighbors allow exactly one local extension. No sign information."""
    F=set.union(*shorten(rows))
    at=defaultdict(set)
    live=set(range(1,n+1))
    for c in F:
        for v in c:
            at[abs(v)].add(c)
    queue=deque(sorted(live))

    while queue:
        i=queue.popleft()
        if i not in live or len(at[i])>12 or not at[i]:
            continue
        U={abs(v) for c in at[i] for v in c}-{i}
        if len(U)>2:
            continue
        for signs in product((-1,1),repeat=len(U)):
            a={j*b for j,b in zip(U,signs)}
            if sum(all(not c.isdisjoint(a|{v}) for c in map(set,at[i]))
                   for v in (-i,i))!=1:
                break
        else:
            live.remove(i)
            for c in at[i]:
                F.remove(c)
                for v in c:
                    if abs(v)!=i:
                        at[abs(v)].remove(c)
            queue.extend(sorted(U))
    return live,F


def projected(n,rows,rng):
    live,F=strip(n,rows)
    idx=Indexed(F)
    common,events=close(idx,reaches(idx))
    live_mask=sum(1<<(j-1) for j in live)
    mask=solve(n,events,rng.getrandbits)&live_mask
    return mask,live,events


def escape():
    rng=Random(7001)
    sizes={}
    trials=0
    for copies in (1,2):
        for j in (range(8) if copies==1 else (3,10)):
            n,F,W=tree(copies,j)
            t=4 if copies==1 else 3
            P=Print(n,F,t,rng)
            # Receiver finishes here. No actual solution used to pick the cut.
            a,U,evidence=projected(P.N,P.rows,rng)
            assert U==set(map(abs,P.col[1:n+1]))
            X,Y=(P.lift(w) for w in W)
            assert all(ok(P.rows,w) for w in (X,Y))
            assert P.pack(X^Y)==(P.f.tag(W[0],t)^P.f.tag(W[1],t))>>1
            d=X^Y
            assert (a&d).bit_count()%2
            assert d.bit_count()>len(U)
            delta=d&sum(1<<(v-1) for v in U)
            E=[sum(1<<(i-1) for i in z) for _,z in evidence]
            assert delta in E
            # Fair coefficients on omitted positions would lose the edge.
            nuisance=d^delta
            b=a^(nuisance&-nuisance)
            assert (b&d).bit_count()%2==0
            key=(n,t,P.N,len(P.rows),len(evidence))
            sizes.setdefault(key,[]).append((d.bit_count(),a.bit_count()))
            trials+=1
    print("projected",trials,sizes,flush=True)


if __name__=="__main__":
    escape()
