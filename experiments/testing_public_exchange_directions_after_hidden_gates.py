"""Blind proposal controls for exchange directions in signed proper clauses."""
from itertools import combinations, product
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import (
    polynomial, rename, relabel, shorten, simplify, enrich,
)
from finding_an_exchange_direction_without_the_two_public_words import (
    candidates, combine, corrected, cover, directions, guesses,
    lift, propose, quotient, simultaneous, span,
)
from recovering_a_witness_from_an_unsigned_public_duration import ok, parity_gate
from transferring_a_corrected_cut_through_an_inactive_guard import Port, image, partitions, pull


def unique():
    rng = Random(1)
    for _ in range(25):
        c = [tuple(x if rng.randrange(2) else -x for x in scope)
             for scope in combinations(range(1,9),3)]
    assert [v for v in range(256) if ok(c,v)] == [85]
    return c


def source(copies):
    # Any unique source is allowed. Here all payload scopes are distinct.
    n = 8*copies
    rows = [tuple(v+(8*i if v>0 else -8*i) for v in c)
            for c in unique() for i in range(copies)]
    u = sum(85<<(8*i) for i in range(copies))
    z = [n+j for j in range(1,n+4)]
    words = [u, u | (1<<n)]

    def edge(x,a,b,neg=0):
        # At x false copy a into b, optionally flipped.
        for i,w in enumerate(words):
            if (w>>(abs(x)-1)&1) == (x<0):
                assert not w>>(b-1)&1
                words[i] |= ((w>>(a-1)&1)^neg)<<(b-1)
        b = -b if neg else b
        rows.extend([(x,a,-b),(x,-a,b)])

    # For either first bit a spanning tree on four positions.
    # The last minus the first value is exactly x1.
    for a,b in zip(z,z[1:4]):
        edge(1,a,b)
    for a,b in [(0,2),(0,3),(3,1)]:
        edge(-1,z[a],z[b],int(b==3))
    # Each subsequent bit chooses between two earlier parents.
    for j in range(2,n+1):
        edge(j,z[j+1],z[j+2])
        edge(-j,z[0],z[j+2])

    h = z[-1]
    for i,(a,b,c) in enumerate([(1,2,0),(1,3,0),(h+2,3,1),(h+3,2,0)],1):
        for j,w in enumerate(words):
            words[j] |= ((w>>(a-1)^w>>(b-1)^c)&1)<<(h+i-1)
        rows.extend(parity_gate((a,b,h+i),c,h+4))
    # This true but asymmetric row spoils every nonzero raw period.
    rows.append((h+1,h+4,z[0]))
    assert all(ok(rows,w) for w in words)
    assert words[0]^words[1]==sum(1<<(v-1) for v in z)
    return h+4,rows,words


def demonstration(copies):
    n,rows,words = source(copies)
    rng = Random(9)
    for seed in range(4):
        cols,F=rename(n,rows,rng)
        a,b = (relabel(w,cols) for w in words)
        W = span(map(polynomial,F))
        trace=[]
        assert not directions(range(1,n+1),W,trace)
        info = {}
        out = propose(n,F,rng.getrandbits,info)
        assert out(a)!=out(b)
        print(copies,seed,n,len(F),trace,info,flush=True)


def empty(rows):
    # Independent satisfiability check on the small private control.
    if not rows:
        return False
    if () in rows:
        return True
    pivot = min(rows,key=len)[0]
    return all(empty([tuple(x for x in row if x!=-s)
                      for row in rows if s not in row]) for s in (pivot,-pivot))


def guarded(seed):
    n,r,w=source(1)
    core = partitions(24,100)
    assert empty(core)
    p = Port(n,r,24,core)
    assert (p.n,len(p.rows))==(37074,129848)
    for neg in (False,True):
        rng = Random(seed)
        cols,f,ch = p.signed(rng,neg)
        info={}
        cut=propose(p.n,f,rng.getrandbits,info)
        assert info["schedule"]==[abs(cols[p.g])]
        assert info["choice"]=="one"
        assert info["leaves"][neg]["free"]==24
        dormant = info["leaves"][1-neg]
        assert (dormant["support"],dormant["left"])==(52,136)
        xs = [image(ch,x) for x in w]
        assert all(ok(f,x) for x in xs)
        assert cut(xs[0])!=cut(xs[1])
        claimed=pull(ch,cut)
        for x in w+[rng.getrandbits(n) for _ in range(64)]:
            assert claimed(x)==cut(image(ch,x))
        # Compare the earlier try_split without a long sweep on
        # an inconsistent side. Only the dormant side can verify.
        B,T=shorten(f)
        reduced=enrich(simplify(B|T,(-cols[p.g],))[1])
        trials=[simplify(reduced,(j,))[0] for i in
                {abs(v) for c in reduced for v in c} for j in (i,-i)]
        assert all(s is not None for s in trials)
        assert (len(trials),max(map(len,trials)))==(272,22)
        print("guard",seed,neg,info["schedule"],dormant["group"],"old max",max(map(len,trials)),flush=True)


def brute_space(rows):
    """Direct permutation on 16 truth values. No polynomial coordinates."""
    def basis(vecs):
        W={}
        for x in vecs:
            while x:
                j=x.bit_length()
                if j not in W:
                    W[j]=x
                    break
                x ^= W[j]
        return list(W.values())
    W = basis(sum(int(not ok((c,),x))<<x for x in range(16)) for c in rows)
    return {a for a in range(16)
            if len(basis(W+[sum((f>>(x^a)&1)<<x for x in range(16))
                             for f in W]))==len(W)}


def filtration():
    rng=Random(14)
    drops=[0]*3
    v=range(1,5)
    universe=[tuple(a*b for a,b in zip(c,e)) for c in combinations(v,3)
              for e in product((1,-1),repeat=3)]
    for _ in range(3500):
        rows=rng.sample(universe,rng.randrange(33))
        W=span(map(polynomial,rows))
        t=[]
        G=directions(v,W,t)
        full={0}
        for a in G:
            full |= {x^a for x in full}
        assert len(full)==1<<len(G) and full==brute_space(rows)
        for i in range(1,len(t)):
            drops[i-1]+=t[i-1]>t[i]
        if () not in W:
            free,U,s=quotient(v,W)
            if () not in U:
                H=directions(free,U,[])
                for a in H:
                    b=lift(a,s)
                    assert b and all(ok(rows,x)==ok(rows,x^b) for x in range(16))
    assert all(drops)
    print("3500 spaces, strict drops",drops,flush=True)


def distribution():
    tight=total=0
    for t in range(1,1<<7):
        D=[s for s in range(1,8) if t>>(s-1)&1]
        a=simultaneous(D)
        feasible=[b for b in range(8) if all((d&b).bit_count()%2 for d in D)]
        assert a in feasible if feasible else a is None
        width=1<<(len(D)-1).bit_length()
        for d in range(1,8):
            good=0
            for e,x in product(range(width),range(8)):
                request=iter([e,x] if width>1 else [x])
                c=guesses(3,D,lambda n:next(request))
                good+=c(d)^c(0)
            assert good==4*(width+int(d in D))
        if a is not None:
            continue
        k=len(cover(D))
        for d in D:
            good=0
            for e,x in product(range(1<<k),range(8)):
                request=iter([e,x])
                c=combine(3,D,lambda n:next(request),{})
                good+=c(d)^c(0)
            assert good==4*((1<<k)+1)
        tight+=D==list(range(1,8))
        total+=1
    print("127 direction sets",total,"mixed",tight,"full",flush=True)


def three_directions():
    rows=[tuple(v+(8*i if v>0 else -8*i) for v in c) for i in range(2) for c in unique()]
    for i in range(19,25):
        rows.extend(parity_gate((i,1 if i<22 else 9),0,24))
    payload=85*257 | 63<<18
    for i,(x,y) in enumerate(product((1,-1),(9,-9))):
        F=rows+[(x,17,-18),(x,-17,18),(-x,y,-17),(-x,-y,-18)]
        words = [w for v in range(4) if ok(F,w:=payload|(v<<16))]
        assert len(words)==2
        for j in range(3):
            rng=Random(117+3*i+j)
            cols,public=rename(24,F,rng)
            a,b=[relabel(w,cols) for w in words]
            info={}
            D=candidates(24,public,info,depth=2)
            assert a^b in D and len(D)==3 and simultaneous(D) is None
            c=corrected(24,public,rng.getrandbits,{})
            assert c(a)!=c(b) and len(c.nonlinear)==4 and not c.linear
            assert all(c(v)==c(v^(1<<t)) for t in range(24) if t not in c.nonlinear
                       for v in (0,a,b,rng.getrandbits(24)))
    print("12 hidden selector tests, 3 directions, 4 addresses",flush=True)


if __name__=="__main__":
    filtration()
    distribution()
    three_directions()
    demonstration(1)
    demonstration(3)
    guarded(987)
