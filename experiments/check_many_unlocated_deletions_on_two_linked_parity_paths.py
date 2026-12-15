"""Track the inferred arcs and all original bits under measured mixing."""
from collections import Counter
from hashlib import sha256
from itertools import combinations,product
from random import Random
from struct import pack

from check_two_hidden_deletions_at_a_repeated_parity_target import (
    PairReader,groups,masks,hidden,raw,pair,closure,emit,observe,
    value,bound,deletions,horn_word,up,
)
from bisecting_the_residual_implications_of_hidden_parity_gates import (ChainReader,site,literal,requirements,closure as implications,forced,public)


def linked(m,left,right,good,offset=2):
    a,b,c=[1<<(offset+j) for j in range(3)]
    n=offset+3
    B=a|b|c
    H=[]; z=0;L=[]
    for s in (0,1):
        u,v=1<<n,2<<n
        X=[1<<(n+2+j) for j in range(m)]
        n+=2+m
        B|=u|v
        L.append((u,v,X))
        z|=sum(X)*s
        for j,t in enumerate(X):
            if j:
                H+=pair([a,b][j%2],0,X[j-1],t,0)
            H+=pair(t,s,u,v,0)+pair(t,1-s,1<<n,2<<n,0)
            n+=2
        H+=pair(c,0,u,v,1)
    H+=pair(L[0][2][left],1,L[1][2][right],c,int(not good))
    for j in range(8):
        p,q=1<<n,2<<n
        H+=pair(a,j&1,p,q,0)+pair(b,(j>>1)&1,q,a,0)+pair(c,j>>2,p,a,int(j!=0))
        n+=2
    assert all((s&~B&~(v^z)).bit_count()<=1 for s,v in H)
    assert closure(n,H)[0]==set(H)
    job=PairReader(n,H)
    assert max((C&B).bit_count() for C in job.parts)==2
    return job,B,z,L,a|b|c


def long(m,c,yes):
    # h is the single external pin at zero, its low is one
    h=1
    X = [2]+[1<<i for i in range(m,1,-1)]
    H=[]
    n=m+1
    z=h|sum(X[:c])
    for j in range(m-1):
        i,t=X[j:j+2]
        H+=pair(t,0,i,h,0) if j<c else pair(i,1,t,h,1)
    u,v=1<<n,2<<n
    H+=pair(X[0],0,u,v,1)+pair(h,0,u,X[c],0)+pair(h,0,v,X[c],0)
    z|=v
    n+=2
    for j in range(c+1,m):
        u,v=1<<n,2<<n
        n+=2
        if j==m-1 and not yes:
            H+=pair(X[j],1,u,v,1)+pair(h,0,u,X[c],0)+pair(h,0,v,X[c],0)
            z|=v
        else:
            H+=pair(X[j],1,u,v,0)
    assert all((s&~X[c]&~(v^z)).bit_count()<=1 for s,v in H)
    assert closure(n,H)[0]==set(H)
    job=ChainReader(n,H)
    return job,X,h,z


def adaptive():
    for m in (15,31,63,127):
        for yes in (True,False):
            for c in (3,m//2,m-3):
                j,X,h,z=long(m,c,yes)
                s=j.node(h,0)
                assert s.answer=="CHAIN" and len(s.path)==m
                assert not s.ends&X[c]
                assert j.d==(5 if yes else 7)
                t={}
                a,w=j.trial(1,t,fixed=h)
                assert a==("YES" if yes else "NO")
                if yes:
                    assert not w&h and all(w&mask!=v for mask,v in j.H)
                if c==3:
                    print("bisect",m,yes,t['steps'],t['longest'],t['halves'])
                    assert t['longest']==(m.bit_length()-2 if yes else 1)
                for p,l in enumerate(s.path):
                    for sign in (0,1):
                        forced_pins=up(j.H,h|site(l),site(l)*((l&1)^(1-sign)))
                        if forced_pins is None: continue
                        f,v=forced_pins
                        part=s.path[p:] if sign else s.path[:p+1]
                        assert all(f&site(b) and bool(v&site(b))==(bool(b&1)==sign) for b in part)
                        if any(s.reach[b]==s.reach[literal(X[c],1)] for b in part):
                            assert f&X[c]
    for m in (5,31):
        for yes in (True,False):
            for x,y in ((1,m-2),(m-2,1)):
                J,B,z,L,abc=linked(m,x,y,yes)
                assert sum((p&B).bit_count()==2 for p in J.parts)==2
                j=ChainReader(J.n,J.H)
                q={}
                a,w=j.trial(7,q)
                assert a==("YES" if yes else "NO")
                for t,(u,v,X) in enumerate(L):
                    f,b=up(J.H,abc|u|v,u)
                    assert (sum(bool(f&i) for _,_,Y in L for i in Y)
                            ==(m if t and yes else 2*m))
                    if not yes:
                        h1=up(J.H,f|L[1-t][0],b)
                        if h1 is not None:
                            assert j.node(f|L[1-t][0],b).answer=='NO'
                print("linked",m,x,y,yes,j.width,a,q['steps'])


def mask_case():
    H=[(7,4),(13,13),(14,8),(14,4),(11,8),(13,8),(7,1),(11,1)]
    F=[(11,1),(11,8),(13,8),(13,13),(14,4),(14,8),(7,4)]
    assert closure(4,F)[0]==set(H)
    assert all((m&~8&~(b^3)).bit_count()<=1 for m,b in F)
    job=ChainReader(4,H)
    for h,G in job.gates.items():
        here,D=requirements(G,4,4)
        if (0,3) not in here:continue
        valid=[g for g in G if all(p in F for p in pair(*g))]
        T,_=requirements(valid,4,4)
        print("spurious",G,D,here,T,forced(implications(here,D),D))
        assert not implications(T).get(0,0)>>3&1
        return
    raise AssertionError("missing raw arc")


def both_needed():
    # With one target fixed the opposite bank still has five mixed selectors.
    u,v,x,y=[1<<i for i in range(2,6)]
    n=36
    B=u|v|x|y
    H=[]
    for j in range(6,n,3):
        t=1<<j
        p,q=2*t,4*t
        H+=(pair(t,0,u,v,0) if j<21 else pair(t,0,x,y,0))+pair(t,1,p,q,0)
    H+=pair(1<<n,1,1<<7,1<<22,0)
    n+=1
    assert all((s&~B&~v).bit_count()<=1 for s,v in H)
    assert closure(n,H)[0]==set(H)
    N,rows,labels,_=emit(n,H,2,7774)
    obs=observe(N,rows)
    R=sorted(closure(n,obs.H)[0])
    assert len(R)==len(H)
    old={}
    prev,w=PairReader(n,R).trial(4,old)
    new={}
    job=ChainReader(n,R)
    got,w=job.trial(4,new)
    assert got=="YES" and prev=="OPEN"
    out=obs.lift(w)
    assert not any(value(N,out,r) for r in rows)
    print("simultaneous",N,len(rows),prev,old['steps'],got,new)


def audit(job,B,z,F,per,stats,examples):
    n=job.n
    H=job.H
    basis=set(F)
    sat=[x for x in range(1<<n) if all(x&m!=v for m,v in F)]
    stats["answer "+str(bool(sat))]+=1
    def at(f,w):
        def watch(h,gates,fixed,value,kept,out):
            true=[g for g in gates if all(row in basis for row in pair(*g))]
            visible,D=requirements(gates,fixed,value)
            valid,_=requirements(true,fixed,value)
            known=implications({(a,b) for a,b in valid if (a,b) in kept})
            stats["retained"]+=len(kept)
            stats["implied"]+=len(kept-valid)
            # A retained arc agrees on the universal slice of the hidden
            # binary graph, including when one original corner was absent.
            for a,b in kept:
                assert known.get(a,0)>>b&1
            unfiltered=implications(valid)
            for a,b in visible-kept:
                if not unfiltered.get(a,0)>>b&1:
                    stats["masked needed"]+=1
                    examples.setdefault("mask",(n,H,F,B,z,fixed,value,a,b))
            if not job.blocks[h]&B&~fixed:
                assert all(bool(site(l)&z)==bool(l&1) for l in raw.bits(out))
        s=job.node(f,w,watch)
        left=(B&~f).bit_count()
        stats["pins"]+=1
        stats[s.answer]+=1
        models={x for x in sat if x&f==w}
        if s.answer=='BLOCK':
            assert B&s.ends
        elif s.answer=='CHAIN':
            hit=[any(site(j)&B for j in s.reach if s.reach[j]==s.reach[l])
                 for l in s.path]
            for a,b in zip(s.path,s.path[1:]):
                assert s.reach[a]>>b&1
                assert all(not (s.reach[x]>>b&1 and s.reach[a]>>x&1)
                           or s.reach[x] in (s.reach[a],s.reach[b]) for x in s.reach)
            assert (s.ends&B) or any(hit)
            if not s.ends&B:
                stats["path only"]+=1
                for j,l in enumerate(s.path):
                    for truth in (False,True):
                        closure_bits=up(H,s.fixed|site(l),s.value|site(l)*((l&1)^(not truth)))
                        if not closure_bits:
                            continue
                        f2,x2=closure_bits
                        span=s.path[j:] if truth else s.path[:j+1]
                        for t in span:
                            assert site(t)&f2 and bool(site(t)&x2)==(bool(t&1)==truth)
                        if not (f2&~s.fixed&B):
                            assert any(hit[:j] if truth else hit[j+1:])
        a,x=job.trial(left,fixed=f,value=w)
        assert ((a=='YES' and x in models) if models else a=='NO')
    at(0,0)
    for f,w in per:
        at(f,w)


def generated(seed=133573):
    rng = Random(seed)
    totals = Counter()
    examples={}
    for n in range(4,10):
        for _ in range(380):
            k = rng.randrange(0,n+1)
            wild = rng.sample(range(n),k)
            B = sum(1<<i for i in wild)
            label = [0]*n
            z = rng.getrandbits(n)
            selected = {}
            options = []
            for i in range(n):
                for j,h in combinations(range(n),2):
                    if i in (j,h) or label[j]!=label[h]:
                        continue
                    for b,e in product(range(2),repeat=2):
                        G = pair(1<<i,b,1<<j,1<<h,e)
                        A = [(m,v) for m,v in G if (m&~B&~(z^v)).bit_count()<=1]
                        if A:
                            options.append((G,A))
            rng.shuffle(options)
            Q = raw.Span([])
            F = []
            heads = []
            for full in [True,False]:
                for G,A in options:
                    scope = G[0][0]
                    if scope in selected or (len(A)==2)!=full:
                        continue
                    i,arms = next(iter(raw.links(n,G).items()))
                    b = int(bool(arms[1]))
                    row = raw.multiply(n,2*i+1-b,arms[b][0])
                    if full:
                        if rng.random()>.21:
                            continue
                        top = row>>(n+1)
                        if not raw.Span(heads).residue(top) and Q.residue(row):
                            continue
                        heads.append(top)
                        Q = raw.Span(Q.basis+[row])
                    elif Q.residue(row):
                        continue
                    selected[scope] = G
                    F.extend(A)
            H = [row for G in selected.values() for row in G]
            if closure(n,F)[0]!=set(H):
                continue
            rng.shuffle(H)
            job=ChainReader(n,H)
            sizes=[(c&B).bit_count() for c in job.parts]
            totals["3+ in one"]+=int(max(sizes,default=0)>=3)
            totals["single corners"]+=len(H)-len(F)
            per=[]
            for j in range(9):
                f=rng.getrandbits(n)&rng.getrandbits(n)
                per.append((f,rng.getrandbits(n)&f))
            audit(job,B,z,F,per,totals,examples)
    print("random",totals)
    assert totals['masked needed'] and totals['implied']


def printed(m,good,count):
    job,B,z,L,abc=linked(m,1,m-2,good)
    u=L[0][0]
    n=job.n
    k=B.bit_count()
    H=job.H[:]
    for j in range(count):
        H.extend(pair(1<<(n+4*count+j),1,u,1<<(n+j),0))
    F=H[:]
    for block in groups(count):
        def move(t):
            return sum((u if j==4*count else 1<<(n+j)) for j in raw.bits(t))
        G=[(move(s),move(b)) for s,b in block]
        H.extend(G)
        F.extend(G[1:])
    n+=5*count
    assert all((s&~B&~(v^z)).bit_count()<=1 for s,v in F)
    assert closure(n,F)[0]==set(H)
    N,rows,labels,_=emit(n,F,2,165)
    obs=observe(N,rows)
    digest=sha256()
    for row in rows:
        digest.update(pack('<I'+'Q'*len(row),len(row),*row))
    def verify(ans,w):
        assert ans==("YES" if good else "NO")
        if good:
            x=obs.lift(w)
            assert not any(value(N,x,r) for r in rows)
            old=sum(x[v]<<j for j,v in enumerate(labels))
            assert all(old&s!=v for s,v in H)
            return sha256(x[1:]).hexdigest()
        assert w is None
        return "-"
    G=sorted(closure(n,obs.H)[0])
    assert len(G)==len(H)
    j=ChainReader(n,G)
    assert j.d==9
    q={};p={};r={}
    a,w=j.trial(k,q)
    h=verify(a,w)
    split=deletions(n,G,k)
    assert (split is None)==bool(count)
    if split:
        verify(a,horn_word(G,*split))
    alt,y=bound(n,G,k,r,cap=8)
    if alt!='OPEN':
        verify(alt,y)
    earlier,v=PairReader(n,G).trial(k,p)
    if earlier!='OPEN':
        verify(earlier,v)
    print("mixed",count,good,N,len(rows),j.width,len(G),a,q,'explicit',bool(split),'width',alt,r["nodes"],r['depth'],'one',earlier,p['steps'],digest.hexdigest(),h)


def affine():
    for F,n,k,z,answer in [
        ([(44,32),(35,1),(56,8),(42,10),(49,49),(19,3),(21,1),(28,24),
          (26,10),(44,44),(14,6),(35,35),(50,18),(13,12),(22,22),
          (37,5),(28,20),(26,0),(14,12),(56,16),(52,32),(21,21),
          (49,1),(52,16),(19,17),(42,0),(13,0),(50,0),(37,33),(22,4)],6,12,56,'NO'),
        ([p for j in (4,8,16) for p in pair(j,0,1,2,0)+pair(j,1,32,64,0)],7,3,0,'YES')]:
        H=sorted(closure(n,F)[0])
        F=[(s,b) for s,b in F if (s&~k&~(b^z)).bit_count()<=1]
        assert closure(n,F)[0]==set(H)
        job=ChainReader(n,H)
        N,rows,_=hidden(n,masks(n,F),9171)
        logs=[]
        ans,w=public(N,rows,k.bit_count(),job.d,logs)
        assert ans==answer
        if w is not None:
            assert not raw.values(rows,raw.point(N,w))
        print("affine",N,len(rows),ans,logs)


if __name__=='__main__':
    mask_case()
    both_needed()
    affine()
    adaptive()
    generated()
    for count in (0,8):
        for yes in (True,False):
            printed(4,yes,count)
