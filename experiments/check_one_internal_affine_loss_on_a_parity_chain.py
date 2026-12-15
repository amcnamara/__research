"""An indispensable interior arc, both signs and the previously missed mixed word."""
from hashlib import sha256
from struct import pack

from bisecting_the_residual_implications_of_hidden_parity_gates import (
    Node,closure as implications,
)
from charging_one_hidden_corner_per_missing_product import Supplemented,public
from check_a_missing_gate_on_the_measured_square_cycle import (
    AffineReader,LocalReader,hidden_gap,ring,square,
)
from check_many_unlocated_deletions_on_two_linked_parity_paths import (
    ChainReader,PairReader,bound,closure,deletions,emit,hidden,horn_word,linked,
    literal,masks,observe,pair,raw,site,up,value,
)
from check_two_hidden_deletions_at_a_repeated_parity_target import front



def source(m,j,yes,copies=0,locks=True):
    assert 1<=j<m-2
    h=1
    X = [2]+[1<<q for q in range(m,1,-1)]
    H=[]
    z=h|sum(X[:j+1])
    for a in range(m-1):
        t,u=X[a:a+2]
        H+=pair(u,0,t,h,0) if a<=j else pair(t,1,u,h,1)
    x,i=X[j:j+2]
    a,b,c,d,g,r,s,t,y = [1<<(m+1+k) for k in (0,1,2,3,4,5,7,9,11)]
    H+=pair(X[0],0,a,b,0)+pair(X[-1],1,c,d,0)
    H+=pair(x,0,i,g,0)+pair(h,1,i,g,0)+pair(g,1,h,x,0)
    H+=square(x,y,r,1)+square(y,i,s,0)+square(h,g,t,0)
    p,q=2*y,4*y
    H+=pair(h,0,a,p,0)+pair(h,0,p,b,1)+pair(h,0,c,q,0)+pair(h,0,q,d,int(not yes))
    F=H.copy()
    F.remove((i|x|h,x))
    B=h|r|s|y|t|p|q
    n=m+15
    if locks:
        e,f=1<<n,2<<n
        n+=2
        B|=e|f
        for k in range(8):
            l,w=1<<n,2<<n
            n+=2
            M=pair(h,k&1,l,w,0)+pair(e,(k>>1)&1,w,h,0)+pair(f,k>>2,l,h,int(k!=0))
            H+=M
            F+=M
    for _ in range(copies):
        l,w,o=1<<n,2<<n,4<<n
        n+=3
        M=pair(l,1,r,o,1)+pair(w,1,r,o,1)+pair(r,1,l,w,0)+pair(o,1,l,w,0)
        H+=M
        F+=M
    assert all((q&~B&~(v^z)).bit_count()<=1 for q,v in F)
    assert closure(n,F)[0]==set(H)
    job=Supplemented(n,H)
    assert sum((part&B).bit_count()==2 for part in job.parts)==1
    assert max((part&B).bit_count() for part in job.parts)==2
    return job,H,F,X,h,g,B,z


def chain_controls(m,j,yes):
    job,H,F,X,h,g,B,z=source(m,j,yes,locks=False)
    ell,Z=hidden_gap(job,F)
    assert ell==job.deficit==1 and job.d==5
    fixed=h|g
    arcs={}
    s=job.node(fixed,0,lambda b,G,f,v,K,U:arcs.update({b:K}))
    assert s.answer=='CHAIN' and not (s.ends&(Z|B))
    assert all(not job.blocks[a]&Z&~fixed for a in s.origins)
    assert len(s.path)==m-1 and s.fixed==fixed
    x,i=X[j:j+2]
    src,dst=literal(x,1),literal(i,1)
    K=set.union(*arcs.values())
    assert (src,dst) in K and (dst^1,src^1) in K
    # No other surviving hidden binary arc can forward this literal.
    T=K-{(src,dst),(dst^1,src^1)}
    assert not implications(T)[src]>>dst&1
    assert s.reach[src]==s.reach[dst]
    assert any(s.reach[src]==s.reach[w] for w in s.path[1:-1])
    touched={site(a) for a in s.reach if any(s.reach[a]==s.reach[w] for w in s.path)}
    assert not any(t&B for t in touched)
    assert set(X)==touched
    assert (x|i|h,x) in H and (x|i|h,x) not in F and not i&z
    # Check the real propagation in both directions from every prospective pivot.
    live=0
    for c,l in enumerate(s.path):
        for sign in (0,1):
            side=s.path[c:] if sign else s.path[:c+1]
            if not any(s.reach[a]==s.reach[src] for a in side):
                continue
            out=up(H,fixed|site(l),site(l)*((l&1)^(1-sign)))
            if out:
                live+=1
                assert out[0]&x and out[0]&i
    log={}
    a,w=job.trial((B&~fixed).bit_count()+1,log,fixed=fixed)
    assert a==('YES' if yes else 'NO')
    if yes:
        assert not w&fixed and all(w&s!=v for s,v in H)
    print("chain",m,j,yes,len(s.path),live,log["steps"])


def low():
    # The two-payment improvement at a fixed orientation.
    x,i,h,g=1,2,4,8
    H=pair(i,0,x,h,0)+pair(x,0,i,g,0)+pair(h,1,i,g,0)+pair(g,1,h,x,1)
    B=0
    for j,l in enumerate((x,i,h)):
        r=1<<(4+3*j)
        B|=7*r
        H+=pair(l,1,r,2*r,1)+pair(4*r,1,r,2*r,0)
        H+=pair(r,1,l,4*r,0)+pair(2*r,1,l,4*r,0)
    z=x
    F=H.copy()
    F.remove((i|x|h,x))
    assert all((s&~B&~(v^z)).bit_count()<=1 for s,v in F)
    assert closure(13,F)[0]==set(H)
    job=Supplemented(13,H)
    assert job.rank==3 and job.deficit==1 and hidden_gap(job,F)==(1,15)
    assert ((x|i|h)&~B).bit_count()==3
    assert job.trial(1)==('YES',0)
    # Pinning one monomial suffices to leave one free.
    for b in job.gates:
        if job.blocks[b]==15:
            for fixed in range(16):
                block=Node("BLOCK",fixed,0,15&~fixed,origins=(b,))
                if (7&~fixed).bit_count()>=2:
                    assert any((7&~(fixed|t)).bit_count()<=1 for t in job.offers(block))


def physical(m,j,yes,copies=0):
    job,H,F,X,h,g,B,z=source(m,j,yes,copies)
    n=job.n+2
    N,rows,labels,_=emit(n,[(s*4,v*4) for s,v in F],2,165)
    obs=observe(N,rows)
    digest=sha256()
    for row in rows:
        digest.update(pack('<I'+'Q'*len(row),len(row),*row))
    k=B.bit_count()
    G=sorted(closure(n,obs.H)[0])
    q=Supplemented(n,G)
    assert len(G)==len(H) and q.deficit==1 and q.free==2+copies
    def verify(ans,w):
        assert ans==("YES" if yes else "NO")
        if yes:
            x=obs.lift(w)
            assert not any(value(N,x,r) for r in rows)
            old=sum(x[v]<<j for j,v in enumerate(labels))>>2
            assert not old&(h|g) and all(old&s!=v for s,v in H)
            return sha256(x[1:]).hexdigest()
        assert w is None
        return "-"
    log={}
    ans,w=q.trial(k+1,log)
    check=verify(ans,w)
    print("recovered",m,j,yes,N,len(rows),q.d,q.width,q.rank,q.free,len(G),ans,
          log,digest.hexdigest(),check)
    t={}
    alt,w=q.trial(k,t)
    if alt!='OPEN':
        verify(alt,w)
    try:
        ChainReader(n,G)
    except ValueError: pass
    else: assert False
    try:
        PairReader(n,G)
    except ValueError: pass
    else: assert False
    t0={}
    old,w=LocalReader(n,G).trial(k,t0)
    if old!='OPEN':
        verify(old,w)
    print('same-budget',alt,t['steps'],'one-payment',old,t0['steps'])
    t1={}
    aux,w=AffineReader(n,G).trial(k,t1)
    if aux!='OPEN':
        verify(aux,w)
    print('affine',aux,t1['steps'],t1['assignments'])
    alt_t={}
    other,w=bound(n,G,k,alt_t,cap=8)
    if other!='OPEN':
        verify(other,w)
    print('width',other,alt_t['nodes'])
    split=deletions(n,G,k)
    if split:
        verify(ans,horn_word(G,*split))
    print('explicit',bool(split))


def comparison(m):
    job,B,u,v=front(m,None)
    n=job.n
    x,y,p,q=[1<<(n+i) for i in range(4)]
    def sq(r,t):
        return pair(x,1,r,t,1)+pair(y,1,r,t,1)+pair(r,1,x,y,0)+pair(t,1,x,y,0)
    H=job.H+sq(u,p)+sq(v,q)
    n+=4
    F=H[:-1]
    assert all((s&~B&~val).bit_count()<=1 for s,val in F)
    assert closure(n,F)[0]==set(H)
    N,rows,_,_=emit(n,F,2,7774)
    obs=observe(N,rows)
    R=sorted(closure(n,obs.H)[0])
    assert len(R)==len(H)
    J=Supplemented(n,R)
    assert J.rank==J.deficit==1 and J.d==4 and hidden_gap(Supplemented(n,H),F)[0]==1
    a,b,c,e={},{},{},{}
    assert LocalReader(n,R).trial(2,a)[0]=='OPEN'
    assert AffineReader(n,R).trial(2,b)[0]=='OPEN'
    ans,w=J.trial(3,c)
    assert ans=='YES' and c['pairs']
    def verify(w):
        out=obs.lift(w)
        assert not any(value(N,out,row) for row in rows)
        return sha256(out[1:]).hexdigest()
    digest=verify(w)
    alt,w=bound(n,R,2,e,cap=8)
    if alt!='OPEN':
        assert alt=='YES'
        verify(w)
    split=deletions(n,R,2)
    if split:
        verify(horn_word(R,*split))
    print("comparison",m,N,len(rows),a["steps"],b["steps"],c["steps"],digest,
          'width',alt,'explicit',bool(split))


def direct():
    H=pair(8,0,4,16,0)+pair(8,1,1,32,0)+square(1,2,4,0)+square(1,2,16,0)
    F=H[:-1]
    assert closure(6,F)[0]==set(H)
    assert all((s&~20&~v).bit_count()<=1 for s,v in F)
    J=Supplemented(6,H)
    assert J.rank==J.deficit==1 and J.d==5
    N,rows,_=hidden(6,masks(6,F),9171)
    logs=[]
    ans,w=public(N,rows,2,5,logs)
    assert ans=="YES" and not raw.values(rows,raw.point(N,w))
    print("direct",N,len(rows),logs)


def original():
    for yes in (True,False):
        for a in (0,1):
            if a:
                J,B,F,*_=ring(5,2,yes)
            else:
                J,B,*_=linked(4,1,2,yes)
                F=J.H
            N,rows,_,_=emit(J.n,F,2,9125 if a else 165)
            obs=observe(N,rows)
            R=sorted(closure(J.n,obs.H)[0])
            job=Supplemented(J.n,R)
            assert job.deficit==a
            ans,w=job.trial(B.bit_count()+a)
            assert ans==("YES" if yes else "NO")
            if yes:
                out=obs.lift(w)
                assert not any(value(N,out,row) for row in rows)
            print("original",a,N,len(rows),ans)


if __name__=='__main__':
    low()
    direct()
    comparison(8)
    for sign in (True,False):
        for m in (15,31,127):
            for j in (2,(m-3)//2,m-4):
                chain_controls(m,j,sign)
        for copies in (0,4,31):
            job,H,F,X,h,g,B,z=source(15,6,sign,copies)
            assert job.rank==3+copies and job.free==2+copies
            assert job.d==9 and hidden_gap(job,F)[0]==job.deficit==1
            t={}
            a,w=job.trial(B.bit_count()+1,t)
            assert a==("YES" if sign else "NO")
            print("growth",job.n,sign,job.rank,job.free,t['steps'])
        physical(9,3,sign,2)
    original()
