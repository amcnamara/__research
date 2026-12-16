"""Publicly choose a varying diagonal, paying one nonlinear interaction.
Only unsigned addresses and signed clauses enter, without a base word.
"""
from collections import defaultdict
from fractions import Fraction
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut
from adding_binary_indicators_before_choosing_the_public_bit import shorten
from hidden_symmetric_words_on_a_public_noise_table import check,test,width
from reading_a_parity_without_an_anchored_public_word import chart,bit,parity


def diagonal_paths(n,rows):
    table=chart(n,rows)
    if table is None:
        return
    m,entry=table
    names=set(entry.values())
    diag=sorted(entry[i,i] for i in range(m))
    binary,ternary=shorten(rows)
    neighbors=defaultdict(set)
    for a,b in binary:
        neighbors[abs(a)].add(abs(b))
        neighbors[abs(b)].add(abs(a))

    scopes=defaultdict(list)
    for c in ternary:
        s=tuple(map(abs,c))
        if len(names.intersection(s))==1:
            scopes[s].append(c)
    switch={}
    paths=defaultdict(list)
    for s,C in scopes.items():
        t,=names.intersection(s)
        if t not in diag:
            continue
        if len(C)==2:
            fixed=set(C[0])&set(C[1])
            if t in switch or len(fixed)!=1:
                return
            a,=fixed
            if abs(a)==t:
                return
            switch[t]=a
        elif len(C)==4 and len({parity(sum((v<0)<<j for j,v in enumerate(c))) for c in C})==1:
            a,b=(i for i in s if i!=t)
            paths[a].append((b,t))
            paths[b].append((a,t))
        else:
            return
    if len(switch)!=m or not paths:
        return
    # Each nonempty parity occurrence, including a repetition of an
    # earlier mask, is a separate path. Exactly one end is a forced zero.
    endpoints={}
    seen=set()
    touch=defaultdict(set)
    for start,pairs in sorted(paths.items()):
        if len(pairs)!=1 or len(neighbors[start])<=1:
            continue
        support=set()
        old,now=None,start
        while True:
            if now in seen:
                return
            seen.add(now)
            options=[p for p in paths[now] if p[0]!=old]
            if not options:
                break
            if len(options)!=1:
                return
            nxt,t=options[0]
            if t in support:
                return
            support.add(t)
            old,now=now,nxt
        if not support or len(neighbors[now])!=1:
            return
        endpoints[now]=support
        for t in support:
            touch[t].update(support)
    if seen!=set(paths) or set(touch)!=set(diag):
        return
    return diag,switch,endpoints,touch


def diagonal_bank(n,rows):
    observation=diagonal_paths(n,rows)
    if observation is None:
        return
    diag,switch,endpoints,touch=observation
    m=len(diag)
    # A field evaluation at one includes a full block, so co-occurrence
    # determines each block, with no ordering of its cells required.
    groups=sorted({tuple(sorted(touch[t])) for t in diag})
    if sum(map(len,groups))!=m or any(any(touch[j]!=set(g) for j in g) for g in groups):
        return
    q=width(m,max(map(len,groups))).q
    draws=defaultdict(list)
    for y,S in endpoints.items():
        key=tuple(sorted(touch[min(S)]))
        draws[key].append(y)
        if len(draws[key])>q*q:
            return
    return diag,switch,q,[(g,draws[g]) for g in groups]


def correction(observation,bits,record=None):
    diag,switch,q,groups=observation
    i=bits((len(diag)-1).bit_length())
    t=diag[i] if i<len(diag) else None
    linear=0
    paths={}
    d=q.bit_length()-1
    for g,ends in groups:
        lazy=bits(d)==0
        j=bits(2*d)
        if not lazy and j<len(ends):
            y=ends[j]
            paths[g]=y
            linear^=bit(y)
    extra=()
    table=0
    if t is not None:
        linear^=bit(t)
        for g,y in paths.items():
            if t in g:
                z=switch[t]
                extra=(abs(z)-1,y-1)
                table=8 if z>0 else 4
    if record is not None:
        record.append((t,paths))
    return Cut(linear,extra,table)


def choose(n,rows,bits):
    received=diagonal_bank(n,rows)
    return correction(received,bits) if received else Cut(bits(n),(),0)


def numerator(q,count):
    # Mean sign, scaled to q**3. Unprinted empty parities contribute +1.
    return q*q+(q-1)*(q*q-2*count)


def verify(m,k,b,rng,ell=2):
    F=test(8,m,k,2,ell,4,3,rng)
    n,H,_,_,_=check(F,rng)
    assert diagonal_bank(n,H) is None
    F.extend(b)
    n,H,cols,x,y=check(F,rng)
    received=diagonal_bank(n,H)
    diag,switch,q,groups=received
    m0=1<<(m-1).bit_length()
    assert q==width(m,b).q and q>=m0*b
    assert all(switch[abs(cols[t])]==cols[F.delta[p]]
               for p,t in F.tags.items() if p[0]==p[1])
    assert {v for _,ends in groups for v in ends}=={abs(cols[t]) for t in F.layout}
    # Re-read every physical endpoint and check its sign difference.
    masks={abs(cols[t]):v for t,v in F.layout.items()}
    coord={abs(cols[t]):p[0] for p,t in F.tags.items() if p[0]==p[1]}
    diff=sum(int(bool((x^y)&bit(t)))<<i for t,i in coord.items())
    assert diff
    for g,ends in groups:
        block=sum(1<<coord[t] for t in g)
        for t in ends:
            assert masks[t]&~block==0
            assert parity(masks[t]&diff)==int(bool((x^y)&bit(t)))
    for _ in range(72):
        log=[]
        cut=correction(received,rng.getrandbits,log)
        t,outs=log[0]
        expected=0
        for g,_ in groups:
            if t in g and (x^y)&bit(t):
                expected^=1
            elif g in outs:
                expected^=int(bool((x^y)&bit(outs[g])))
        assert cut(x)^cut(y)==expected and len(cut.nonlinear)<=2

    # Every possible nonzero diagonal, including the sparse controls.
    # No assumption that every such direction survives these clauses.
    worst=Fraction(1)
    for a in range(1,1<<m):
        means=[]
        for g,ends in groups:
            hits=sum(parity(masks[t]&a) for t in ends)
            mu=Fraction(numerator(q,hits),q**3)
            r=sum(a>>coord[t]&1 for t in g)
            if r:
                assert Fraction(1,q)<=mu<=Fraction(1,m0)
            else:
                assert mu==1
            means.append((mu,r))
        prod=Fraction(1)
        sub=Fraction(0)
        slots=m0
        for mu,r in means:
            prod*=mu
            sub+=r*(1+1/mu)
            slots-=r
        expected=prod*(1-sub/m0)
        direct=prod*slots-sum(r*prod/mu for mu,r in means)
        assert expected==direct/m0
        gain=-expected/2
        assert gain>=Fraction(1,2*m0*q**len(groups))
        if a==diff:
            actual=gain
        worst=min(worst,gain)
    return n,len(H),len(F.layout),q,len(groups),diff,worst,actual


if __name__=="__main__":
    rng=Random(16618)
    for m,k,b in [(4,1,4),(6,2,2),(8,3,2),(7,1,2),(5,2,2)]:
        print(m,k,b,*verify(m,k,b,rng),flush=True)
