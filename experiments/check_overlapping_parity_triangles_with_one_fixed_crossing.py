"""Test a growing fan of overlapping parity circuits with mixed poles."""
from check_many_unlocated_deletions_on_two_linked_parity_paths import (
    pair,closure,bound,raw,deletions,emit,observe,value,
)
from charging_one_hidden_corner_per_missing_product import Supplemented
from charging_selector_arms_in_large_parity_summands import Arms, analyze, public


def locks(m,sign,offset=2,lock=True,r=9):
    e,v,c=[1<<(offset+j) for j in range(3)]
    n=offset+3
    H=[];F=[]
    for j in range(m):
        x,u,p,q=[1<<(n+t) for t in range(4)]
        n+=4
        L=pair(x,0,u,e,0)+pair(u,1,x,v,1)+pair(e,1,x,v,1)+pair(v,1,u,e,0)+pair(x,1,p,q,0)+pair(x,1,p,e,0)
        H+=L
        F+=[a for a in L if a!=(x|e|u,e)]
    left=1<<n;n+=1
    g=1<<n;n+=1
    M=pair(g,1,v,left,0)+pair(v,1,e,g,0)+pair(left,1,e,g,0)+pair(e,1,v,left,0)
    for j in range(1,r):
        w=1<<n
        n+=1
        M+=pair(e,1,v,w,0)+pair(e,1,left,w,0)
        left=w
    H+=M;F+=M
    B=e|v
    if lock:
        a,b,w=[1<<(n+i) for i in range(3)]
        n+=3
        B|=a|b|c|w
        for k in range(8):
            l,s=1<<n,2<<n;n+=2
            G=pair(a,k&1,l,s,0)+pair(b,(k>>1)&1,s,w,0)+pair(c,k>>2,l,w,int(not (sign and not k)))+pair(a,1,l,w,0)
            H+=G;F+=G
        G=pair(w,1,a,b,0)+pair(w,1,a,c,0)+pair(w,1,a,e,0)+pair(e,1,v,w,0)
        H+=G;F+=G
    assert all((s&~B&~b).bit_count()<=1 for s,b in F)
    cf=closure(n,F)[0]
    assert cf==set(H), (len(cf),len(H),list(cf-set(H))[:3])
    A=Supplemented(n,H)
    return A,B,H,F

def ordering(H):
    from collections import Counter
    D={}
    for s,v in H:
        if s not in D:D[s]=s
        D[s]^=v
    freq=Counter(D.values())
    return sorted(H,key=lambda p:(freq[D[p[0]]],p))

def assess(r):
    A,B,H,F=locks(7,False,r=r)
    S=H[84:84+2*(2*r+2)]
    cols=[]
    for a in range(0,len(S),2):
        m,b=S[a]
        changes=b^S[a+1][1]
        i=m^changes
        cols.append(raw.multiply(A.n,2*i+1-bool(i&b),2*changes+(1-((changes&b).bit_count()&1))))
    span=lambda c:len(raw.Span(c).basis)
    rank=span(cols)
    width=max(span(cols[:j])+span(cols[j:])-rank for j in range(len(cols)))
    assert width==2 and rank==r+2
    J=Arms(A.n,H)
    assert J.a==4 and J.d==r+3 and len(A.blocks)==1 and not J.rank
    assert any(len(G)==2*r+2 and len({i for i,*_ in G})==4 for G in J.gates.values())
    print("fan",r,A.n,J.d,J.a,rank,width)
    # The first three columns complete a 4-cycle with the first spoke.
    assert not cols[0]^cols[1]^cols[2]^cols[3]
    previous=cols[3]
    for j in range(4,len(cols),2):
        assert not previous^cols[j]^cols[j+1]
        previous=cols[j]
    return J



def physical(m,r,sign,seed=165):
    base,B,H,F=locks(m,sign,r=r)
    n=base.n
    N,rows,labels,_=emit(n,F,2,seed)
    obs=observe(N,rows)
    G=ordering(closure(n,obs.H)[0])
    assert len(G)==len(H)
    J=Arms(n,G)
    t={}
    a,w=J.trial(6,t)
    print("mixed",sign,N,len(rows),J.width,len(J.plan.parts),J.original_d,J.d,J.a,a,t,J.max_offers)
    assert a==('YES' if sign else 'NO')
    assert len(base.blocks)==1 and J.original_d==5*m+r+39 and J.d==r+3
    assert J.a==4 and not J.rank
    def verify(w):
        x=obs.lift(w)
        assert not any(value(N,x,t) for t in rows)
        old=sum(x[v]<<j for j,v in enumerate(labels))
        assert all(old&s!=b for s,b in H)
    if sign:
        verify(w)
    assert deletions(n,G,6) is None
    info={}
    assert bound(n,G,6,info,cap=4)[0]=='OPEN'
    assert info['nodes']==1555
    print("width",info)
    t2={}
    b,v=bound(n,G[::-1],6,t2,cap=4)
    if b=='YES':
        verify(v)
    print("reverse",b,t2['nodes'])
    return J


def contradictory():
    x=1
    H=[]
    for i in [1,4]:
        y,u,v=1<<i,2<<i,4<<i
        H+=pair(x,1,u,v,1)+pair(y,1,u,v,0)+pair(u,1,x,y,0)+pair(v,1,x,y,0)
    assert closure(7,H)[0]==set(H)
    J=Arms(7,H)
    assert J.rank==1 and J.a==7 and J.node(2,2).answer=='YES' and J.forced_off==1
    # All gates are present. Setting lows zero and deleting one target
    # in each unequal pair meets the promise.
    assert all((s&~36&~b).bit_count()<=1 for s,b in H)
    return J


def stored():
    x,y,r,s,t,u,v=[1<<j for j in range(7)]
    H=[]
    for pole in [x,y]:
        H+=pair(pole,0,r,t,0)+pair(pole,0,t,u,0)+pair(pole,1,u,v,0)+pair(pole,0,v,s,0)
    H+=pair(r,1,x,y,0)+pair(s,1,x,y,0)
    J=Arms(7,H)
    B=u|v
    z=x|y
    assert all((m&~B&~(b^z)).bit_count()<=1 for m,b in H)
    assert closure(7,H)[0]==set(H)
    assert len(J.gates)==1 and J.node(y,y).answer=='BLOCK'
    assert analyze(J.gates[0],y,y)==({x,r,s,t,u},None)
    # Pinning either sign at the offered internal representative pays
    # both deletions, and no other proposed variable is itself deleted.
    for b in (0,1):
        from bisecting_the_residual_implications_of_hidden_parity_gates import up
        assert up(H,y|u,y|b*u)[0]&B==B
    return J


def pins():
    from itertools import product
    from bisecting_the_residual_implications_of_hidden_parity_gates import up,site
    count=unpaid=trigger=0
    for J,B in [(stored(),96),(contradictory(),36)]:
        words=[x for x in range(128) if all(x&m!=v for m,v in J.H)]
        for digits in product(range(3),repeat=7):
            f=sum(1<<i for i,j in enumerate(digits) if j!=2)
            v=sum(1<<i for i,j in enumerate(digits) if j==1)
            S=J.node(f,v)
            left=B&~S.fixed
            if S.answer in ('BLOCK','CHAIN'):
                paid=False
                for i in J.offers(S):
                    out=[up(J.H,S.fixed|i,S.value|i*b) for b in (0,1)]
                    paid |= all(not z or z[0]&left for z in out)
                if not paid:
                    unpaid+=1
                    assert any(site(l)&left for m in S.path for l in S.reach
                               if S.reach[l]==S.reach[m])
                trigger+=1
            A=[x for x in words if x&f==v]
            a,w=J.trial((B&~f).bit_count(),fixed=f,value=v)
            assert (a=='YES' and w in A) if A else a=='NO'
            count+=1
        print('pin case',len(words),J.forced_off)
    print('pins',count,trigger,unpaid)


def unbounded(m):
    x,u,v=1,2,4
    H=pair(x,1,u,v,0)
    for j in range(m):
        y=8<<j
        H+=pair(u,1,x,y,0)+pair(y,1,u,v,0)+pair(v,1,x,y,0)
    n=m+3
    assert closure(n,H)[0]==set(H)
    J=Arms(n,H)
    assert J.a==n and len(J.gates)==1 and J.trial(0)[0]=='YES'
    C=[]
    for i in range(0,len(H),2):
        msk,val=H[i]
        diff=val^H[i+1][1]
        C.append(raw.multiply(n,2*(msk^diff),2*diff))
    rank=lambda T:len(raw.Span(T).basis)
    w=max(rank(C[:i])+rank(C[i:])-rank(C) for i in range(len(C)))
    print('poles',J.a,w)
    assert w<=2


def checks():
    from check_one_internal_affine_loss_on_a_parity_chain import source
    from check_a_missing_gate_on_the_measured_square_cycle import square
    from check_many_unlocated_deletions_on_two_linked_parity_paths import masks,hidden
    for y in [True,False]:
        j,H,F,X,h,g,B,z=source(15,6,y,4)
        A=Arms(j.n,H)
        t={}
        a,w=A.trial(B.bit_count(),t)
        assert a==('YES' if y else 'NO')
        assert A.rank==7
        if y:
            assert all(w&m!=b for m,b in H)
        print("affine",a,A.a,A.d,A.rank,t["steps"])
    F=pair(8,0,4,16,0)+pair(8,1,1,32,0)+square(1,2,4,0)+square(1,2,16,0)[:-1]
    N,rows,_=hidden(6,masks(6,F),9171)
    logs=[]
    ans,w=public(N,rows,2,6,logs)
    assert ans=="YES" and not raw.values(rows,raw.point(N,w))
    print("generic",N,len(rows),logs)


if __name__=="__main__":
    pins()
    checks()
    for r in (5,11,31,127):
        assess(r)
        unbounded(r)
    for yes in (True,False):
        physical(9,12,yes)
