"""Recover the relevant alphabet and compute a cut after shuffling all names.

Uses the entire proper ternary input, including all alias and padding rows.
Common exterior names are allowed even in the nonlinear correction.
"""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from adding_a_local_correction_to_a_public_parity import Cut
from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel
from decoding_two_public_words_from_an_affine_space_of_odd_moments import basis
from filtering_the_public_prefix_before_choosing_its_difference import (
    chart, solve,
)
from one_corrected_parity_on_all_active_dummy_pairs import (
    Observations, Protected, columns, degree_cap, example, get, insert, low_weights,
    satisfied, source, synthesize,
)


def separate(n,H):
    found=chart(n,H)
    if not found:
        return
    d,entry=found
    deg=Counter(abs(t) for c in H for t in c)
    high={j for j in deg if deg[j]>100*d*d}
    late=set(entry.values())
    if high & late:
        return
    meet=defaultdict(set)
    for c in H:
        q={abs(t) for t in c}-high
        for i in q:
            meet[i].update(q)
    queue=list(late)
    while queue:
        v=queue.pop()
        for u in meet[v]-late:
            late.add(u)
            queue.append(u)
    sites=set(range(1,n+1))-late
    # A dummy filler appears in opposite pairs throughout the retained rows.
    involved={tuple(sorted(c,key=abs)) for c in H
              if any(abs(t) in late for t in c)}
    active=set()
    for c in involved:
        for j,t in enumerate(c):
            if abs(t) in sites and c[:j]+(-t,)+c[j+1:] not in involved:
                active.add(abs(t))
    if not active<=high or len(active)>d:
        return
    return d,sites,active


def split(P,active):
    """Independent seed directions for the boundary, and the kernel motions.

    Input rows are one-based. Seeds are on the ordered list of sites,
    kernel motions are bit vectors on the original positions.
    """
    pivot={}
    kernel=[]
    a=solve(P.rows,0)
    mask=sum(1<<(t-1) for t in active)
    for j,t in enumerate(P.sites):
        v=solve(P.rows,1<<(t-1))^a
        key=v & mask
        s=1<<j
        while key:
            p=key.bit_length()-1
            if p not in pivot:
                pivot[p]=s,v,key
                break
            b,u,h=pivot[p]
            key^=h
            v^=u
            s^=b
        if not key and v:
            kernel.append(v)
    return [s for s,v,key in pivot.values()],kernel


def on_slots(kernel,J):
    """All possible common offsets at the selected positions."""
    directions=basis(sum(((v>>j)&1)<<i for i,j in enumerate(J))
                     for v in kernel)
    return list(low_weights(list(directions.values()),len(directions)))


def solve_on_kernel(n,points,kernel,h,stats=None):
    data=[p for p in points if p[0]!=p[1]]
    if not data:
        return
    # Merge common columns only if their behavior agrees on every motion.
    # At two addresses any useful product needs a kernel-invariant column.
    moved=0
    for u in kernel:
        moved|=u
    if h<=2:
        reduced=[(x&~moved,y&~moved) for x,y in data]
        return synthesize(n,reduced,h,stats)
    # Append each kernel motion as the *difference* from the first
    # reading. This distinguishes positions with different motions even
    # when they coincide on the chosen section.
    x=data[0][0]
    labels=columns(n,data+[(x,x^u) for u in kernel])[0]
    change=0
    for x,y in data:
        change|=x^y
    assert not moved&change
    varying=[i for i in labels if change>>i&1]
    same=[i for i in labels if not change>>i&1]
    ans=synthesize(n,[(x&~moved,y&~moved) for x,y in data],2,stats)
    if ans:
        return ans
    # General fixed h. All copies of each pair under the projected
    # motions must obey the *same* table. Common affine terms cancel.
    for r in range(3,h+1):
        for s in range(1,r+1):
            for first in combinations(varying,s):
                for rest in combinations(same,r-s):
                    J=first+rest
                    shifts=on_slots(kernel,J)
                    c0=[0]*(1<<r)
                    linear={i:0 for i in varying}
                    j=0
                    for x,y in data:
                        u,w=[sum(((z>>t)&1)<<i for i,t in enumerate(J))
                             for z in (x,y)]
                        for delta in shifts:
                            for t in varying:
                                linear[t]|=(((x^y)>>t)&1)<<j
                            c0[u^delta]^=1<<j
                            c0[w^delta]^=1<<j
                            j+=1
                    p={}
                    for t,c in linear.items():
                        insert(p,c,1<<t,0)
                    for t,c in enumerate(c0):
                        insert(p,c,0,1<<t)
                    ans=get(p,(1<<j)-1,J)
                    if ans is not None:
                        return ans


def read(n,H,h,stats=None):
    info=separate(n,H)
    if not info:
        return
    d,sites,active=info
    # Keep a polynomial clock even when a malicious input invents a large d.
    if d>2*n.bit_length()**2 or d<4 or d&(d-1):
        return
    try:
        calls=Observations(n,H,sites)
    except ValueError:
        return
    coords,kernel=split(calls.test,active)
    points=[]
    cap=(1+max(1,h))*degree_cap(d,2*d**3)
    for u in low_weights(coords,cap):
        p=calls.pair(u)
        if not p:
            return
        points.append(p)
    if stats is not None:
        stats.update(d=d,exterior=len(sites),boundary=len(active),
                     rank_boundary=len(coords),moves=len(kernel),prefixes=len(points))
    return solve_on_kernel(n,points,kernel,h,stats)


def chooser(n,H,h,bits):
    return read(n,H,h) or Cut(bits(n),(),0)


def moving_common(rng):
    # A product with one common factor works only on the section.
    # With both moving positions we can reconstruct the invariant XOR.
    points=[(1+8,2+8),(1,4),(2,4)]
    assert synthesize(5,points,2)
    assert not solve_on_kernel(5,points,[24],2)
    # A single difference factor alone is too weak if h=0. For two
    # linear coordinates, the only nonzero displacements at weight one
    # are 1,2. The parity 3 misses the sum, at weight two.
    assert synthesize(2,[(0,y) for y in (0,1,2)],0)
    assert not synthesize(2,[(0,y) for y in (0,1,2,3)],0)
    ans=solve_on_kernel(5,points,[24],3)
    assert ans and len(ans.nonlinear)==3
    for u,v in points:
        for offset in (0,24):
            assert ans(u^offset)^ans(v^offset)
    checked=0
    for _ in range(50):
        kernel=[rng.getrandbits(3)<<3 for _ in range(2)]
        cases=[(u|(y<<3),v|(y<<3))
               for u,v in [(1,2),(2,4),(4,1),(1,4),(4,2),(2,1)]
               for y in [rng.getrandbits(3)]]
        all_pairs=[(u^x,v^x) for u,v in cases for x in low_weights(kernel,2)]
        for h in (2,3):
            proposed=solve_on_kernel(6,cases,kernel,h)
            assert bool(proposed)==bool(synthesize(6,all_pairs,h))
            if proposed:
                assert all(proposed(u)^proposed(v) for u,v in all_pairs)
            checked+=1
    print('offset systems',checked,flush=True)


def extended(rng):
    ref=example('triangle',13,rng)
    extra=[tuple(t+(4 if t>0 else -4) for t in c) for c in source(9)]
    R=[u^(rng.getrandbits(4)<<5) for u in ref.R]
    for i in range(0,16,4):
        for t in R[i:i+4]:
            R[i+3]^=t&480
    F=Protected(8,source(13)+extra,4,R,ref.polynomials+ref.extra,ref.field,ref.modes)
    n,H=F.full()
    perm,rows=rename(n,H,rng)
    stats={}
    cut=read(n,rows,2,stats)
    assert cut and len(cut.nonlinear)==2 and stats['moves']==4
    assert stats['rank_boundary']==4 and stats['boundary']==4
    assert {abs(perm[i]) for i in F.addr}==separate(n,rows)[2]
    # Check the cut on all offsets without moving the untouched bits.
    keep=cut.linear|sum(1<<j for j in cut.nonlinear)
    lookup={abs(t)-1:(j,t<0) for j,t in enumerate(perm[1:]) if keep>>(abs(t)-1)&1}
    def test(z):
        return cut(sum((((z>>j)&1)^neg)<<u for u,(j,neg) in lookup.items()))
    for i in range(256):
        x,y=F.pair(i)
        assert (test(x)^test(y))==int(x!=y)
        if i==157:
            assert x!=y and satisfied(rows,relabel(x,perm),relabel(y,perm))
    print('extra',n,len(rows),stats,flush=True)


def main(seed=720):
    rng=Random(seed)
    moving_common(rng)
    extended(rng)
    for kind in ('one','triangle','clique'):
        F=example(kind,13,rng)
        n,H=F.full()
        for trial in range(2):
            perm,rows=rename(n,H,rng)
            stats={}
            cut=read(n,rows,2,stats)
            print(kind,trial,stats,flush=True)
            assert stats['rank_boundary']==4
            assert (cut is None)==(kind=='clique')
            assert stats['boundary']==4
            _,sites,active=separate(n,rows)
            assert active=={abs(perm[v]) for v in F.addr}
            assert all(abs(perm[v]) in sites for v in range(1,F.n+1))
            if cut is not None:
                assert len(cut.nonlinear)==(2 if kind=='triangle' else 0)
                for j in range(16):
                    x,y=[relabel(v,perm) for v in F.pair(j)]
                    assert (cut(x)^cut(y))==int(x!=y)
                    if j==13:
                        assert x!=y and satisfied(rows,x,y)
            else:
                bits=lambda length:rng.getrandbits(length)
                fallback=chooser(n,rows,2,bits)
                assert not fallback.nonlinear


if __name__=='__main__':
    main()
