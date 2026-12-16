"""Full k=2 instance of the fixed walk, with every public ternary.

Compact arrays avoid making a second Python tuple list during name changes.
Only n and the signed rows enter the loop finder. No source or direction
information passes to the parity selector.
"""
from array import array
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import relabel
from one_corrected_parity_on_all_active_dummy_pairs import example,source
from one_public_walk_for_all_constant_correction_sizes import (
    Protected,Schedule,pair_count,satisfied,
)
from square_root_gain_from_the_dummy_public_differences import arity,shape
from parities_for_a_short_change_of_the_public_diagonal import (
    answer,chart,counts,compare,
)


class Triples:
    def __init__(self,rows=()):
        self.data=array('i')
        self.extend(rows)

    def append(self,row):
        self.data.extend(row)

    def extend(self,rows):
        for row in rows:
            self.append(row)

    def __iter__(self):
        it=iter(self.data)
        return zip(it,it,it,strict=True)

    def __len__(self):
        return len(self.data)//3


class Printer(Protected):
    # Same defining methods as Protected. Omit provenance annotations.
    def enter(self,*indices):
        pass

    def mark(self,start,vertices):
        pass

    @property
    def rows(self):
        return self.storage

    @rows.setter
    def rows(self,rows):
        self.storage=Triples(rows)


def incidence(n,rows):
    """Shorten by collecting 8-bit sign masks. Count near pairs twice."""
    r=n.bit_length()
    mask=(1<<r)-1
    sign={}
    for c in rows:
        x,y,z=sorted(c,key=abs)
        group=abs(x)|(abs(y)<<r)|(abs(z)<<(2*r))
        p=(x<0)+2*(y<0)+4*(z<0)
        sign[group]=sign.get(group,0)|(1<<p)
    used=bytearray(n+1)
    for key,p in sign.items():
        if p & (p>>1) & 85:
            used[(key>>r)&mask]=1
            used[key>>(2*r)]=1
        if p & (p>>2) & 51:
            used[key&mask]=1
            used[key>>(2*r)]=1
        if p & (p>>4) & 15:
            used[key&mask]=1
            used[(key>>r)&mask]=1
    cells=[i for i in range(1,n+1) if not used[i]]
    data=defaultdict(list)
    for key,p in sign.items():
        u=key&mask
        v=(key>>r)&mask
        w=key>>(2*r)
        if used[u]+used[v]+used[w]==1:
            a,b=[i for i in (u,v,w) if not used[i]]
            data[a,b].append(p.bit_count())
    assert len(data)==comb(len(cells),2)
    adj=Counter()
    for pair,counts_here in data.items():
        if counts_here==[2,2]:
            adj.update(pair)
        else:
            assert counts_here==[1]*4
    bottom=min(adj[i] for i in cells)
    loops=[i for i in cells if adj[i]==bottom]
    assert len(loops)==bottom+1 and len(cells)==comb(len(loops)+1,2)
    return loops


def signed(n,H,rng):
    perm=array('i',[0])
    perm.extend((-i if rng.getrandbits(1) else i) for i in range(1,n+1))
    tail=perm[1:]
    rng.shuffle(tail)
    perm[1:]=tail
    raw=H.data
    out=Triples()
    for j in reversed(range(0,len(raw),3)):
        x,y,z=raw[j],raw[j+1],raw[j+2]
        out.append((perm[z] if z>0 else -perm[-z],
                    perm[x] if x>0 else -perm[-x],
                    perm[y] if y>0 else -perm[-y]))
    return perm,out


def compact_control(rng):
    ref=example('clique',13,rng)
    F=Printer(ref.n,source(13),ref.m,ref.R,ref.polynomials+ref.extra,ref.field,ref.modes)
    n,rows=F.full()
    assert list(rows)==ref.rows and F.pair(13)==ref.pair(13)
    _,body=signed(n,rows,rng)
    d,ids=chart(n,body)
    assert incidence(n,body)==[ids[i,i] for i in range(d)]
    print('compact',n,len(body),flush=True)


def generate(rng):
    m,d,field,T,K=shape(2)
    assert d==field.degree==4 and T==4 and K==64
    ref=example('clique',13,rng)
    polys=[f+[0]*(K-len(f)) for f in ref.polynomials+ref.extra]
    polys.extend([[0]*K for _ in range(2*pair_count(d))])
    F=Printer(m,source(13),d,ref.R,polys,field,Schedule(field.q,[field.q]*2))
    n,rows=F.full()
    assert n==arity(*shape(2))==1909322
    a,b=F.pair(13)
    assert a!=b and satisfied(rows,a,b)
    for x in range(16):
        assert F.direct(F.raw(x))[:2]==ref.direct(ref.raw(x))[:2]
    expected=[F.tags[j,j] for j in range(d)]
    print('generated',m,d,n,len(rows),flush=True)
    del F
    p,H=signed(n,rows,rng)
    del rows
    return n,H,sorted(abs(p[u]) for u in expected),relabel(a,p),relabel(b,p)


def main():
    rng=Random(306)
    compact_control(rng)
    n,H,want,a,b=generate(rng)
    loops=incidence(n,H)
    assert loops==want
    assert satisfied(H,a,b)
    delta=a^b
    assert sum((delta>>(j-1))&1 for j in loops)==2
    # Both radius choices receive the same loops, with no indication
    # of which two positions have changed.
    for t in (1,2):
        w=counts(3,t)
        start=0
        hit=0
        for s in range(1,4):
            if w[s]:
                for _ in range(comb(3,s)):
                    c=answer(loops,t,lambda j:start)
                    assert c==answer(loops,t,lambda j:start+w[s]-1)
                    assert not c.nonlinear
                    hit+=(c(a)^c(b))*w[s]*8
                    start+=w[s]
        for i in range(8):
            c=answer(loops,t,lambda j:start if j==9 else i)
            hit+=(c(a)^c(b))*((1<<9)-start)
        rate=Q(hit,4096)
        expected=compare(3,t)
        assert expected[1]<=rate-Q(1,2)<=expected[2]
        print('checked',len(H),loops,t,'rate',rate,flush=True)


if __name__=='__main__':
    main()
