"""A two-position correction that improves balanced diagonal parity.

The loop indices are recovered on the physical ternaries. The changed
cell and the guard used by the product are chosen before seeing a word.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut, parity
from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel
from one_corrected_parity_on_all_active_dummy_pairs import example
from parities_for_a_short_change_of_the_public_diagonal import index
from short_changes_on_all_signed_rows_of_the_public_walk import (
    generate,incidence,satisfied,
)


def guards(loops,H):
    """The base is the sole co-occurring name seen twice with both signs."""
    source=set(loops)
    seen=defaultdict(list)
    for c in H:
        for t in c:
            if abs(t) in source:
                seen[abs(t)].append(c)
    ans=[]
    for i in loops:
        links=defaultdict(list)
        for c in seen[i]:
            for j in c:
                if abs(j)!=i:
                    links[abs(j)].append(c)
        # Every shared control f is repeated in two clauses and has the
        # same sign there. Its two clauses contain a second array cell.
        # That cell co-occurs *four* times with i. Only the base co-occurs
        # twice with opposite signs. Keep opposite polarity partners only.
        options=[]
        for j,rows in links.items():
            if len(rows)==2 and {j,-j}<=set(rows[0])|set(rows[1]):
                same=set(rows[0])&set(rows[1])
                assert len(same)==1
                options.append(next(iter(same)))
        assert len(options)==1
        ans.append(options[0])
    return ans


def addresses(loops,control,A,U,J):
    assert set(A).isdisjoint(U) and set(A).isdisjoint(J) and set(U).isdisjoint(J)
    body=sum(1<<(loops[i]-1) for i in A)
    correction=tuple([abs(control[i])-1 for i in U]+[loops[i]-1 for i in J])
    p=sum(1<<j for j,i in enumerate(U) if control[i]<0)
    mask=(1<<len(U))-1
    table=sum(1<<x for x in range(1<<len(correction))
              if parity((x^p)&mask) and parity(x>>len(U)))
    return Cut(body,correction,table)


def split(V,s,j):
    y=index(len(V),s,j)
    return [x for i,x in enumerate(V) if (y>>i)&1],[x for i,x in enumerate(V) if not (y>>i)&1]


def correct(loops,control,i,q=1,b=1):
    d=len(loops)
    assert d%2==0 and q>=1 and b>=1 and q+b<=d//2
    i,j=divmod(i,comb(d,d//2))
    A,r=split(list(range(d)),d//2,j)
    i,j=divmod(i,comb(len(r),q))
    U,r=split(r,q,j)
    J,_=split(r,b,i)
    return addresses(loops,control,A,U,J)


def choose(n,H,bits,q=1,b=1):
    try:
        loops=incidence(n,H)
        control=guards(loops,H)
    except (AssertionError,ValueError):
        return Cut(bits(n),(),0)
    d=len(loops)
    if d%2 or d//2<q+b:
        return Cut(bits(n),(),0)
    # At four bits the pair in A is the only lost edge, independently
    # of the order outside A. Balance those six choices directly.
    if d==4:
        return correct(loops,control,bits(12)%6)
    count=comb(d,d//2)*comb(d//2,q)*comb(d//2-q,b)
    r=(count*d**4).bit_length()
    return correct(loops,control,bits(r)%count,q,b)


def improvement(d,q,b):
    return Q(d,2*(d-1))+Q(2*q*b,d*(d-1))


def all_pairs(d,q,b):
    # Each reading has d cell bits, then the same d change bits.
    loops=range(1,d+1)
    control=range(d+1,2*d+1)
    total=comb(d,d//2)*comb(d//2,q)*comb(d//2-q,b)
    rates=Counter()
    for k in range(total):
        c=correct(loops,control,k,q,b)
        for i,j in combinations(range(d),2):
            z=(1<<i)|(1<<j)
            x=(z<<d)|((k*i+j)&((1<<d)-1))
            hit=c(x)^c(x^z)
            assert hit>=parity(c.linear&z)
            rates[i,j]+=hit
    assert {Q(v,total) for v in rates.values()}=={improvement(d,q,b)}
    # Before excluding coinciding indices the two independent flips
    # have negative sign. Adding a zero-length component repairs it.
    mean=1-2*improvement(d,q,b)*Q(d-1,d)
    assert mean==-Q(4*q*b,d*d)
    print('raw',d,q,b,total,improvement(d,q,b),mean,flush=True)


def shuffled(rng):
    F=example('clique',13,rng)
    n,H=F.full()
    powers=[]
    for _ in range(3):
        perm,rows=rename(n,H,rng)
        loops=incidence(n,rows)
        control=guards(loops,rows)
        def correct_name(v):
            t=F.delta[v,v]
            return perm[abs(t)]*(1 if t>0 else -1)
        assert dict(zip(loops,control))=={abs(perm[F.tags[j,j]]):correct_name(j)
                                          for j in range(4)}
        powers.append(sum(t<0 for t in control))
        cand=[correct(loops,control,i) for i in range(6)]
        scores=[]
        for k in range(16):
            x,y=[relabel(z,perm) for z in F.pair(k)]
            s=[int(c(x)^c(y)) for c in cand]
            assert sum(s)==5*int(x!=y)
            if x!=y:
                scores.append(sum(s[i%6] for i in range(4096)))
        assert sorted(scores)==[3413]*8+[3414]*4
        assert choose(n,rows,lambda _:490)==cand[490%6]
    print('signed raw',powers,'rates',Counter(scores),flush=True)


def full(rng):
    n,H,checked,x,y=generate(rng)
    loops=incidence(n,H)
    control=guards(loops,H)
    assert loops==checked and satisfied(H,x,y)
    eq=[]
    for i,g in zip(loops,control):
        bit=1<<(abs(g)-1)
        change=int((x^y)>>(i-1)&1)
        assert not ((x^y)&bit)
        assert (bool(x&bit)^(g<0))==bool(change)
        eq.append(change)
    assert sum(eq)==2
    cand=[correct(loops,control,i) for i in range(6)]
    result=[c(x)^c(y) for c in cand]
    assert sum(result)==5
    print('actual',n,len(H),loops,control,result,sum(result[i%6] for i in range(4096)))


if __name__=='__main__':
    for abc in ((4,1,1),(6,2,1),(8,1,1),(8,2,2),(10,2,3)):
        all_pairs(*abc)
    shuffled(Random(406))
    full(Random(571))
