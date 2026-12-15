"""Reorder and test the public rank-loss partition on linked triangles."""
from check_many_unlocated_deletions_on_two_linked_parity_paths import (
    pair,closure,bound,raw,deletions,emit,observe,value,
)
from charging_one_hidden_corner_per_missing_product import Supplemented
from random import Random

from recovering_a_low_loss_partition_of_parity_products import Recovered,partition,limit,public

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
    nodes=[v]+[1<<(n+j) for j in range(r-1)]
    n+=r-1
    for j,x in enumerate(nodes):
        a=nodes[(j+1)%r]
        w=1<<n;n+=1
        G=pair(e,1,x,a,0)+pair(e,1,x,w,0)+pair(e,1,w,a,0)
        H+=G;F+=G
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

def physical(m,r,sign,seed=165):
    base,B,H,F=locks(m,sign,r=r)
    n=base.n
    N,rows,labels,_=emit(n,F,2,seed)
    obs=observe(N,rows)
    G=ordering(closure(n,obs.H)[0])
    assert len(G)==len(H)
    J=Recovered(n,G,4,1)
    t={}
    a,w=J.trial(6+J.deficit,t)
    print("mixed",sign,N,len(rows),J.width,len(J.plan.parts),J.original_d,J.d,J.deficit,a,t)
    assert a==('YES' if sign else 'NO')
    assert len(base.blocks)==1 and J.original_d==5*m+2*r+36
    def verify(w):
        x=obs.lift(w)
        assert not any(value(N,x,t) for t in rows)
        old=sum(x[v]<<j for j,v in enumerate(labels))
        assert all(old&s!=b for s,b in H)
    if sign:
        verify(w)
    old={}
    class Limit(Exception):
        pass
    class Capped(Supplemented):
        def node(self,*args):
            if old["steps"]>=5000:
                raise Limit
            return super().node(*args)
    prior=Capped(n,G)
    try:
        alt,v=prior.trial(6,old)
        assert alt==a
        if sign:
            verify(v)
    except Limit:
        alt='CAPPED'
    print('prior',alt,prior.d,old['steps'])
    # Remove the shuffle for this orientation-sensitive comparison only.
    log={}
    verdict,v=base.trial(6,log)
    assert verdict==a
    if sign:
        given=sum((v>>j&1)<<obs.variables.index(site) for j,site in enumerate(labels))
        verify(given)
    print("unshuffled prior",verdict,log["steps"])
    assert deletions(n,G,6) is None
    info={}
    assert bound(n,G,6,info,cap=4)[0]=='OPEN'
    assert info['nodes']==1555
    print("width",info)
    t2={}
    b,v=bound(n,G[::-1],6,t2,cap=4)
    assert b==('OPEN' if sign else 'NO')
    print("reverse",b,t2['nodes'])
    return J


def permutations():
    for m,r in ((9,12),(12,14),(32,48),(73,117)):
        base,B,H,F=locks(m,False,r=r)
        assert len(base.blocks)==1 and not base.rank
        assert base.d==5*m+2*r+36 and base.width==m+4
        assert len(H)==2*(6*m+3*r+36)
        rng=Random(11)
        p=list(range(len(H)//2))
        biggest=0
        for j in range(12):
            rng.shuffle(p)
            J=Recovered(base.n,H,4,1,order=p)
            assert J.plan.rank==base.d-1
            assert J.plan.long==J.plan.long_rank==2 and J.deficit==1
            assert len(J.plan.packs)==1
            biggest=max(biggest,J.d)
        direct=Recovered(base.n,H,base.d,0)
        if 2*r>limit(4,1):
            try:
                Recovered(base.n,H,limit(4,1),0)
            except ValueError:
                pass
            else:
                raise AssertionError("missed the large exact component")
        # The complete fundamental graph includes all r triangles.
        # At a cutoff below that size the zero-loss guarantee can refuse.
        assert direct.d==2*r
        print('orders',m,r,base.d,direct.d,biggest)


def random_tests():
    rng=Random(176442)
    count=0
    heavy=0
    for h in range(1,8):
        for target in range(4):
            for _ in range(50):
                n=rng.randrange(6,27)
                dim=n*h-target
                gens=[1<<i for i in range(dim)]
                gens.extend(rng.randrange(1,1<<dim) for j in range(target))
                rng.shuffle(gens)
                named=[]
                sumrank=0
                for a in range(n):
                    piece=gens[a*h:(a+1)*h]
                    sumrank+=len(raw.Span(piece).basis)
                    named.extend((v,a) for v in piece)
                    for _ in range(5):
                        v=0
                        for y in piece:
                            if rng.randrange(2):
                                v^=y
                        if v:
                            named.append((v,a))
                rng.shuffle(named)
                columns=[v for v,a in named]
                t=sumrank-dim
                P=partition(columns,h,t)
                assert P.rank==dim and P.loss<=t
                assert len(P.packs)<=h*t
                owners=max(len({named[j][1] for j in S}) for S in P.parts)
                assert owners<=max(1,t+h*t+h*t*(t+1))
                count+=1
                heavy+=P.long_rank>t
    print("generated",count,heavy)
    assert heavy


def affine():
    from check_one_internal_affine_loss_on_a_parity_chain import source
    from check_many_unlocated_deletions_on_two_linked_parity_paths import masks,hidden
    from check_a_missing_gate_on_the_measured_square_cycle import square
    for sign in (True,False):
        job,H,F,X,h,g,B,z=source(15,6,sign,4)
        J=Recovered(job.n,ordering(H),9,1)
        assert J.rank==7 and J.original_loss==1
        t={}
        ans,w=J.trial(B.bit_count()+J.deficit,t)
        assert ans==("YES" if sign else "NO")
        if sign:
            assert all(w&s!=v for s,v in H)
        print("affine",sign,J.rank,J.deficit,J.d,ans,t["steps"])
    F=pair(8,0,4,16,0)+pair(8,1,1,32,0)+square(1,2,4,0)+square(1,2,16,0)[:-1]
    N,rows,_=hidden(6,masks(6,F),9171)
    logs=[]
    ans,w=public(N,rows,2,5,1,logs)
    assert ans=="YES" and not raw.values(rows,raw.point(N,w))
    print("generic",N,len(rows),logs)


if __name__=="__main__":
    permutations()
    random_tests()
    affine()
    for yes in (True,False):
        physical(9,12,yes)
