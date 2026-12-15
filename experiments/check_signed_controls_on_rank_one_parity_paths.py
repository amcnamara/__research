"""The lifted cycle, its two-control comparison and a width-one obstruction."""
from itertools import combinations,product
from check_bisections_of_path_products_on_mixed_equations import (
    setup, examples, emit, observe, value, columns, paths, closure, pair,
)
from charging_selector_arms_in_large_parity_summands import Arms,raw
from proving_the_midpoint_rejections_on_the_measured_rows import simple
from choosing_signed_conjunctions_to_cover_the_measured_parities import (
    PairClasses, public,
)
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from check_horn_deletions_that_change_under_identical_mixed_rows import masks


def signed(w,off=2,turn=-1):
    terms=[]
    for j,x in enumerate(w):
        i=1<<(x+off)
        terms.append((i,int((x not in w[:j])^(j==turn))))
    G=[]
    for j,(i,b) in enumerate(terms):
        u,c=terms[j-1]
        v,d=terms[(j+1)%len(terms)]
        G.append((i,b,u,v,c^d))
    n=off+1+max(w)
    H=[c for g in G for c in pair(*g)]
    assert len(closure(n,H)[0])==len(H)
    return n,G,H

def ring(m):
    assert m>=4
    # edges A_j--B_(j+d) for d=0,1,2,3; traverse two Hamiltonian cycles.
    return [z for shift in (0,2) for j in range(m) for z in (j,m+((j+1+shift)%m))]
def net(m,yes):
    n,G,H=signed(ring(6),turn=12 if yes else -1)
    v,a,e,b=[1<<(j+2) for j in (0,7,9,2)]
    F=H[:];B=(1<<n)-4
    groups=[]
    for j in range(m):
        x,u,p,q=[1<<(n+i) for i in range(4)]
        n+=4
        R=[]
        for T in ([(a,1),(v,1),(u,1),(x,0),(e,1),(b,1)],[(a,1),(v,1),(p,1),(x,1),(q,1),(b,1),(e,1)]):
            for (r,c),(i,t),(s,d) in zip(T,T[1:],T[2:]):
                R.append((i,t,r,s,c^d))
        U=[w for g in R for w in pair(*g)]
        F.extend(w for w in U if w!=(x|u|e,e))
        H.extend(U);G.extend(R)
        groups.append(x)
    assert all((s&~B&~v).bit_count()<=1 for s,v in F)
    assert closure(n,F)[0]==set(H)
    return n,G,H,F,B,sum(groups)

def broken(m):
    assert m>=6 and not m%2
    s=[1<<j for j in range(4,4+m)]
    W=[]
    fresh=4+m
    for pole in [4,8]:
        for j in range(0,m,2):
            W.extend([pole,s[j],1<<fresh,s[j+1]])
            fresh+=1
        W.extend([pole,1<<fresh,1<<(fresh+1),1<<(fresh+2)])
        fresh+=3
    G=[(i,1,W[j-1],W[(j+1)%len(W)],int(i in s)) for j,i in enumerate(W)]
    H=[c for g in G for c in pair(*g)]
    assert len(closure(fresh,H)[0])==len(H)
    assert all((t&~b&~12).bit_count()<=1 for t,b in H)
    return fresh,G,H

def port():
    n,G,H=setup(4,examples()[1])
    H=[(s,(b^32)&s) for s,b in H]
    N,rows,_,_=emit(n,H,5,1802)
    obs=observe(N,rows)
    J=PairClasses(n,sorted(closure(n,obs.H)[0]))
    mark=obs.masks[obs.marker]
    assert not J.left
    for b in (0,1):
        answer,w=J.solve(f=mark,v=b*mark)
        assert Arms(n,J.H).trial(0,fixed=mark,value=b*mark)[0]==answer
        if b:
            assert answer=="YES"
            t=obs.lift(w)
            assert t[obs.marker]==1 and not any(value(N,t,r) for r in rows)
        else:
            assert answer=="NO" and not simple(J.H,mark,0)
            assert all(simple(J.H,mark|4,z) for z in (0,4))
        print("port",obs.marker,b,answer,w)


def control(m,good):
    n,G,H,F,B,W=net(m,good)
    V,L=columns(n,H)
    assert len(paths(V))==2*m+2 and len(raw.Span(V).null)==2*m+1
    assert len(raw.unsplit(n,raw.links(n,H)).basis)==0
    if good:
        assert all((s&(W|16128))!=b for s,b in H)
    J=PairClasses(n,H)
    assert len(J.cold)==1 and not J.left
    assert J.solve()[0]==("YES" if good else "NO")
    print('net',m,good,n,len(V),len(paths(V)))
    if m==20:
        return
    N,rows,ids,_=emit(n,F,2,1815)
    obs=observe(N,rows)
    recovered=sorted(closure(n,obs.H)[0])
    assert len(recovered)==len(H)
    baseline=Arms(n,recovered)
    assert baseline.a==4*m+12 and baseline.node().answer=="BLOCK"
    log={}
    class Capped(Arms):
        def node(self,*args):
            if log['steps']>=2048:
                raise TimeoutError
            return super().node(*args)
    try:
        ans,w=Capped(n,recovered).trial(12,log)
        print("prior",m,ans,log['steps'])
        assert ans==('YES' if good else 'NO')
        if good:
            out=obs.lift(w)
            assert not any(value(N,out,r) for r in rows)
    except TimeoutError:
        print('prior',m,'capped')
    if not good:
        for d in range(3):
            for sites in combinations(range(n),d):
                f=sum(1<<j for j in sites)
                assert any(not simple(recovered,f,sum(v<<j for v,j in zip(vals,sites)))
                           for vals in product((0,1),repeat=d))
        bits=sum(obs.masks[ids[i]] for i in (2,3,8))
        assert all(simple(recovered,bits,sum(z<<j for z,j in zip(vals,raw.bits(bits))))
                   for vals in product((0,1),repeat=3))
    log={}
    answer,w=PairClasses(n,recovered).solve(log=log)
    assert log['choice']==0 and log['trials']==1
    if good:
        assert answer=='YES'
        full=obs.lift(w)
        assert not any(value(N,full,r) for r in rows)
    else:
        assert answer=='NO'
    print("actual",N,len(rows),answer,log)


def obstacle(m):
    n,G,H=broken(m)
    V,L=columns(n,H)
    assert raw.Span(V).null==[(1<<len(V))-1]
    job=PairClasses(n,H)
    assert not job.cold
    assert all(sum(k in edge for edge in job.edges)<=7 for k in job.terms)
    assert job.solve()[0]=='OPEN'
    for a in (0,1):
        w=(1<<n)-4
        if a:
            # All poles and shifted selectors true. The bridge middles
            # are false, and all three private connectors per end true.
            for t in (4+m,4+m+m//2+3):
                w^=((1<<(m//2))-1)<<t
        else:
            # Both poles false, paired middles true.
            w^=12
            for t in (4+m+m//2,n-3):
                w^=7<<t
        assert all(w&s!=b for s,b in H)
    print("single circuit",m,n,len(G),len(job.left))


def dense():
    G=[(1,1,2,4,0),(2,1,1,8,0),(4,1,1,8,0),(8,1,2,4,0)]
    for b in (0,1):
        H=[t for i,a,x,y,e in G for t in pair(i,a,x,y,e^int(i==1 and b))]
        J=PairClasses(4,H)
        for pins in product(range(3),repeat=4):
            f=sum(1<<i for i,b in enumerate(pins) if b!=2)
            v=sum(1<<i for i,b in enumerate(pins) if b==1)
            word=next((j for j in range(16) if j&f==v and all(j&s!=c for s,c in H)),None)
            assert J.solve(len(G),f=f,v=v)[0]==("NO" if word is None else "YES")
        N,rows,names=hidden(4,masks(4,H),1815)
        logs=[]
        a,w=public(N,rows,4,logs)
        assert a=='YES' and not raw.values(rows,raw.point(N,w))
        print("dense",N,len(rows),logs)


if __name__=="__main__":
    port()
    dense()
    for m in (4,13,20):
        for yes in (False,True):
            control(m,yes)
    for m in (6,8,10,18,24,40):
        obstacle(m)
