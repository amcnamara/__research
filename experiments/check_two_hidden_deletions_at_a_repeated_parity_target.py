"""Test one joint charge on both signs, including forced paths and Horn controls."""
from collections import Counter
from itertools import combinations,product
from random import Random
from hashlib import sha256
from struct import pack

from check_horn_deletions_that_change_under_identical_mixed_rows import groups,masks,hidden
from horn_deletions_on_the_measured_cubic_span import deletions,horn_word
from dependent_parity_squares_around_one_clause import raw,pair,safe
from check_binary_phases_and_shared_passive_inputs import closure
from reading_triangle_components_before_a_physical_pin import emit,observe,value
from compatible_selector_arms_on_hidden_cubic_maps import Omission
from charged_components_from_public_cross_dependencies import decide as bound
from check_monomial_components_at_the_hidden_horn_budget import path
from one_double_payment_after_an_indirect_parity_conflict import PairReader,public,up


def front(m,mode,offset=2):
    u,v,a,b,c=[1<<i for i in range(offset,offset+5)]
    H=[]
    for i in range(m):
        t=1<<(offset+5+3*i)
        H+=pair(t,0,u,v,0)+pair(t,1,2*t,4*t,0)
    n=offset+5+3*m
    B=u|v
    if mode is not None:
        p=1<<(offset+6)
        H+=pair(a,0,u,v,1)+pair(b,0,p,2*p,int(not mode))
        B|=p|a|b|c
        for j in range(8):
            s,r = 1<<n,2<<n
            H+=pair(a,j&1,s,r,0)+pair(b,(j>>1)&1,r,a,0)+pair(c,j>>2,s,a,int(j!=0))
            n+=2
    assert closure(n,H)[0]==set(H)
    assert all((s&~B&~v).bit_count()<=1 for s,v in H)
    job=PairReader(n,H)
    assert job.rank==0
    return job,B,u,v


def buried(m,gap,yes,offset=2):
    assert m>=4 and 0<=gap<m-1
    a,b,c,u,v=[1<<(offset+i) for i in range(5)]
    x=[1<<(offset+5+i) for i in range(m)]
    n=offset+5+m
    H=[]
    for i,t in enumerate(x):
        if i:
            H+=pair([a,b][i%2],0,x[i-1],t,0)
        H+=pair(t,0,u,v,0)+pair(t,1,1<<n,2<<n,0);n+=2
    H+=pair(c,0,u,v,1)
    if not yes:
        H+=pair(c,0,1<<(offset+5+m+2*gap),2<<(offset+5+m+2*gap),1)
    for j in range(8):
        s,r=1<<n,2<<n
        H+=pair(a,j&1,s,r,0)+pair(b,(j>>1)&1,r,a,0)+pair(c,j>>2,s,a,int(j!=0))
        n+=2
    B=u|v|a|b|c
    if not yes:
        B|=1<<(offset+5+m+2*gap)
    assert all((s&~B&~z).bit_count()<=1 for s,z in H)
    assert closure(n,H)[0]==set(H)
    job=PairReader(n,H)
    assert job.rank==0
    return job,B,u,v,a|b|c,x


def shared(m,mode,count):
    job,B,u,v=front(m,mode)
    n=job.n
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
    assert all((s&~B&~v).bit_count()<=1 for s,v in F)
    assert closure(n,F)[0]==set(H)
    job=PairReader(n,H)
    assert not any((part&B).bit_count()>1 and not part&u for part in job.parts)
    assert job.owner[u]&v
    return job,B,F,u,v


def physical(mode,pads,seed=7):
    orig,B,F,u,v=shared(7,mode,pads)
    n=orig.n
    k=B.bit_count()
    N,rows,labels,_=emit(n,F,2,seed)
    obs=observe(N,rows)
    assert len(obs.variables)==n
    job=PairReader(n,sorted(closure(n,obs.H)[0]))
    assert job.d==9 and len(job.H)==len(orig.H)
    digest=sha256()
    for row in rows:
        digest.update(pack('<I'+'Q'*len(row),len(row),*row))
    def verify(ans,x):
        if not mode:
            assert ans=='NO' and x is None
            return '-'
        assert ans=='YES'
        out=obs.lift(x)
        assert not any(value(N,out,r) for r in rows)
        back=sum(out[j]<<i for i,j in enumerate(labels))
        assert all(back&s!=v for s,v in orig.H) and bool(back&u)!=bool(back&v)
        return sha256(out[1:]).hexdigest()
    s0,s1={},{}
    old,w=job.trial(k,s0,pairs=False)
    if old!='OPEN':
        verify(old,w)
    got,x=job.trial(k,s1)
    h=verify(got,x)
    dec=deletions(n,job.H,k)
    if pads:
        assert dec is None
    else:
        assert dec is not None
        verify(got,horn_word(job.H,*dec))
    alt,oldlog,newlog={},{},{}
    omission=Omission(n,job.H)
    c,y=omission.complete(omission.best(),k,alt)
    assert c=='OPEN'
    c2,y=safe.decide(n,job.H,k,oldlog,cap=8)
    if c2!='OPEN':
        verify(c2,y)
    c3,y=bound(n,job.H,k,newlog,cap=8)
    if c3!='OPEN':
        verify(c3,y)
    if pads and mode:
        assert old=='OPEN' and got=='YES'
    print('mixed',pads,mode,N,len(rows),job.width,len(job.H),old,s0['steps'],got,s1['steps'],
          s1['offers'],s1['double'],'explicit',bool(dec),'arms',len(alt['both']),
          'safe',c2,'width',c3,newlog['nodes'],newlog['depth'],digest.hexdigest(),h)


def remote(m,pos):
    # Two prescribed deletions, neither itself at the beginning of the
    # forced path. Every explicit orientation within budget needs both.
    n,H,B,d,e,f,x=path(m,True)
    abc=d|e|f
    first=x[m//2]
    second=x[pos]<<m
    B|=second
    for u in (first,second):
        for _ in range(6):
            i,j,h,p,q=[1<<(n+t) for t in range(5)]
            n+=5
            H+=pair(i,1,u,p,0)+pair(j,1,p,q,0)+pair(h,1,q,u,1)
    z=sum(x[m//2+1:])+sum(x[m//2:])*(1<<m)
    assert all((s&~B&~(z^v)).bit_count()<=1 for s,v in H)
    assert closure(n,H)[0]==set(H)
    job=PairReader(n,H)
    P=sum(job.owner[1<<j] for j in raw.bits(abc))
    node=job.step(P,abc,0)
    assert job.owner[first]==job.owner[second]
    assert node.path==sum(x) and not B&sum(node.choices)
    assert not any((u|v)==(first|second) for group in job.gates.values() for i,b,u,v,e in group)
    rep=node.path&-node.path
    assert (rep|second) in job.options(node,P)
    seen=0
    for t in job.settings(node,rep|second):
        got=up(H,node.fixed|rep|second,t)
        assert got and not B&~got[0]
        seen+=1
    assert seen==4
    print("remote",m,pos,n,job.d,len(job.options(node,P)),seen)


def dropped():
    p,t,h,u,v,x,y,a,b,c,d=[1<<i for i in range(11)]
    B=p|u|v
    H=pair(h,1,p,t,0)+pair(t,0,u,v,1)+pair(t,1,x,y,1)
    H+=pair(p,0,a,b,0)+pair(p,1,c,d,0)
    assert all((s&~B&~(z^y)).bit_count()<=1 for s,z in H)
    assert closure(11,H)[0]==set(H)
    job=PairReader(11,H)
    assert job.step().choices==(p,)
    P=job.owner[p]
    for w in (0,p):
        s=job.step(P,p,w)
        assert s.answer=="OPEN" and not s.path and not s.choices
        assert (u|v) in job.options(s,P)
    assert job.trial(3,pairs=False)[0]=="OPEN"
    got,z=job.trial(3)
    assert got=="YES" and all(z&s!=v for s,v in H)
    print("paid free activation",z)


def audit(job,B,totals):
    seen=set()
    def visit(P,fixed,value):
        s=job.step(P,fixed,value)
        if (P,s.fixed,s.value) in seen:
            return
        seen.add((P,s.fixed,s.value))
        assert not P&B&~s.fixed
        extra=any((c&B).bit_count()==2 and not P&c for c in job.parts)
        totals[s.reason or s.answer]+=1
        if s.answer in ('YES','NO'):
            return
        good=[]
        D=job.options(s,P) if extra else []
        for m in [*s.choices,*D]:
            c=job.owner[m&-m]
            assert not m&~c and not c&P
            if (c&B).bit_count()!=m.bit_count():
                continue
            reach=m | (s.path if m&s.path else 0)
            if B & c & ~reach:
                continue
            good.append(m)
            for a in job.settings(s,m):
                h=up(job.H,s.fixed|m,a)
                totals['double children' if m.bit_count()==2 else 'single children']+=1
                if h:
                    assert not c&B&~h[0]
                    visit(P|c,*h)
        assert good,(job.n,job.H,B,P,fixed,value,s)
        totals['needs double']+=int(all(m.bit_count()==2 for m in good))
    visit(0,0,0)


def generated(seed=972035):
    rng = Random(seed)
    totals = Counter()
    tiny=None
    for n in range(4,11):
        for _ in range(280):
            k = rng.randrange(2,min(n,5))
            wild = rng.sample(range(n),k)
            B = sum(1<<i for i in wild)
            label = [rng.randrange(k+1) for j in range(n)]
            for j,i in enumerate(wild):
                label[i] = max(0,j-1)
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
                        if rng.random()>.52:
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
            job = PairReader(n,H)
            counts=[(c&B).bit_count() for c in job.parts]
            assert max(counts,default=0)<=2 and counts.count(2)<=1
            totals['double initial']+=int(2 in counts)
            audit(job,B,totals)
            ans,w=job.trial(k)
            sat={x for x in range(1<<n) if all(x&m!=v for m,v in F)}
            assert (ans=="YES" and w in sat) if sat else ans=="NO"
            totals['instances']+=1
            totals['extra corners']+=len(H)-len(F)
            totals['full '+ans]+=1
            if n==6 and k==2 and 2 in counts and ans=='NO' and tiny is None:
                tiny=F
    print("certified charges",totals)
    assert tiny
    return tiny


def controls():
    for m in (3,8,31):
        for mode in (None,False,True):
            job,B,u,v=front(m,mode)
            k=B.bit_count()
            q={};p={}
            old,_=job.trial(k,q,pairs=False)
            ans,x=job.trial(k,p)
            assert ans==('NO' if mode is False else 'YES')
            if x is not None:
                assert all(x&s!=t for s,t in job.H)
            if mode is None:
                for w in (0,u,v,u|v):
                    assert job.step(job.owner[u],u|v,w).answer=='YES'
            if m>=8 and mode is not False:
                assert old=='OPEN'
            print("repeated",m,mode,old,q['steps'],ans,p['steps'],p['offers'])
    for m in (5,11,31):
        for pos in (1,m//2,m-2):
            for yes in (False,True):
                job,B,u,v,abc,X=buried(m,pos,yes)
                P=sum(job.owner[1<<i] for i in raw.bits(abc))
                s=job.step(P,abc,0)
                assert s.path==sum(X) and not (u|v)&sum(s.choices)
                assert (u|v) in job.options(s,P)
                for w in (0,u,v,u|v):
                    h=up(job.H,abc|u|v,w)
                    valid=yes and w in (u,v)
                    assert bool(h)==(w in (u,v))
                    child=job.step(P|job.owner[u],abc|u|v,w)
                    assert child.answer==('YES' if valid else 'NO')
                    if h:
                        assert h[0]&sum(X)==h[1]&sum(X)==sum(X)
                ans,x=job.trial(B.bit_count())
                assert ans==("YES" if yes else "NO")
        for pos in (1,m-2):
            remote(m,pos)


def arbitrary(tiny):
    reuse = [p for j in (4,8,16) for p in pair(j,0,1,2,0)+pair(j,1,32,64,0)]
    for n,F,answer in ((6,tiny,'NO'),(7,reuse,'YES')):
        J=PairReader(n,sorted(closure(n,F)[0]))
        if n==7:
            assert J.trial(2,pairs=False)[0]=='OPEN'
        N,rows,_=hidden(n,masks(n,F),9171)
        log=[]
        ans,x=public(N,rows,2,J.d,log)
        assert ans==answer
        if x is not None:
            assert not raw.values(rows,raw.point(N,x))
        print("affine",n,N,len(rows),ans,J.d,log)


if __name__=='__main__':
    controls()
    dropped()
    arbitrary(generated())
    for pads in (0,7):
        for yes in (False,True):
            physical(yes,pads)
