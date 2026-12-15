"""Check both physical verdicts, including the price of previous readers.

Only the verifier converts source labels to physical addresses. The public
pinned call receives the physical rows, literal pins (including mask zero)
and the remaining budget.
"""
from collections import Counter
from itertools import product

from check_bisections_of_path_products_on_mixed_equations import (
    pair, columns, closure, emit, value, projection, rank,
)
from charging_a_conflict_through_hidden_high_products import (
    Conflict, sparse, input_names, raw, public, up,
)
from charging_selector_arms_in_large_parity_summands import Arms
from choosing_signed_conjunctions_to_cover_the_measured_parities import PairClasses
from paying_for_one_hidden_site_on_a_long_forced_parity_path import greedy
from realizing_a_truth_table_on_one_measured_parity_cycle import (
    compact_majority, check, immunity,
)
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from check_horn_deletions_that_change_under_identical_mixed_rows import masks


I,A,D,P,C,Q,T,B=tuple(1<<j for j in range(2,10))
G=[(I,1,A,B,1),(A,1,I,D,0),(D,1,A,P,1),(P,0,D,C,0),(P,0,C,I,0),
   (I,1,P,Q,0),(Q,1,I,T,0),(T,1,Q,B,0),(B,1,T,I,0)]


def paired(n,gates):
    H=[w for g in gates for w in pair(*g)]
    F=[w for w in H if w!=(I|A|B,I)]
    assert len(F)+1==len(H)==len(set(H))
    assert all((m&~v&~P).bit_count()<=1 for m,v in F)
    assert closure(n,F)[0]==set(H)
    return H,F


def no_pins():
    F=pair(1,0,2,4,1)+pair(1,1,2,8,0)
    assert all((m&~(v^4)&~1).bit_count()<=1 for m,v in F)
    N,rows,_=hidden(4,masks(4,F),1841)
    ans,w=public(N,rows)
    assert ans=='YES' and not raw.values(rows,raw.point(N,w))
    print('dense',N,len(rows),ans,w)


def all_pins():
    n=10
    H,F=paired(n,G)
    V,L=columns(n,H)
    assert rank(V)==rank(projection(L))==8
    job=Conflict(n,H)
    assert job.cube()[0]=='YES'
    assert job.node(I,I)==('SPLIT',A|B,I,I)
    for j in range(2):
        f,v=up(H,I|A,I|j*A)
        assert f&P and v&P==(1-j)*P
    # Two idle inputs are irrelevant. Check truth on the original sublist.
    valid=[x for x in range(0,1<<n,4) if all(x&m!=b for m,b in F)]
    counts=Counter()
    def both(f,v,block):
        assert not f&P
        counts['splits']+=1
        a=block&-block
        for b in (0,a):
            child=up(H,f|a,v|b)
            assert child is not None and child[0]&P
            counts['charged']+=1
    for trial in product((-1,0,1),repeat=n-2):
        f=sum(4<<j for j,v in enumerate(trial) if v>=0)
        v=sum(4<<j for j,v in enumerate(trial) if v==1)
        ans,x=job.pinned(1,f,v,check=both)
        assert ans!='OPEN' and (ans=='YES')==any(not (y^v)&f for y in valid)
        if x is not None:
            assert x&f==v and all(x&m!=b for m,b in F)
        counts[ans]+=1
    assert counts==dict(YES=3316,NO=3245,splits=8,charged=16)
    print('all pin settings',len(valid),dict(counts))


def locks(gates,start):
    bits=[1<<j for j in range(start,start+8)]
    E=list(gates)
    for k in range(2):
        u=bits[k*4:k*4+4]
        E.extend((P,k,a,b,0) for a,b in zip(u,u[1:]))
    return E,sum(bits[::4]+bits[3::4]),bits[0]|bits[4],bits[3]


def stretch(extra,h):
    n=10+extra
    path=[I,Q,T]+[1<<(10+j) for j in range(extra)]+[B,I]
    gates=G[:6]+[(v,1,u,w,0) for u,v,w in zip(path,path[1:],path[2:])]
    for j in range(h):
        x,y,z=[1<<(n+i) for i in range(3)]
        n+=3
        gates.extend([(x,1,P,y,0),(x,1,P,z,1),(x,1,y,z,0)])
    return n,gates

def growing():
    for t in (0,5,16,32):
        n,gates=stretch(t,t)
        gates,f,v,L=locks(gates,n)
        n+=8
        H,F=paired(n,gates)
        V,E=columns(n,H)
        assert len(V)==15+4*t and rank(V)==len(V)-1
        assert rank(V)-rank(projection(E))==len(raw.unsplit(n,raw.links(n,H)).basis)==t
        old=Arms(n,H)
        assert (old.a,old.d)==(7+t,9+t)
        job=Conflict(n,H)
        for j,answer in enumerate(('NO','YES')):
            g,w=f|I,v|I|L*j
            assert job.node(g,w)==('SPLIT',A|B,g,w)
            stats={}
            assert job.pinned(1,g,w,log=stats)[0]==answer
            assert stats['depth']==stats['SPLIT']==1
            stats={}
            assert old.trial(1,stats,fixed=g,value=w)[0]==answer
            assert stats['steps']==3
        print('unbounded orders',n,t,old.a,old.d,stats['steps'])


def receive(n,F,seed):
    N,rows,ids,marker=emit(n,F,2,seed)
    obs,t,job=input_names(N,rows)
    def read(w):
        return sum(obs.masks[ids[j]] for j in raw.bits(w))
    def pins(f,v):
        return {t:0,**{ids[j]:int(bool(v>>j&1)) for j in raw.bits(f)}}
    assert marker==obs.marker
    assert {(read(m),read(v)) for m,v in F}==set(obs.H)
    assert len(job.H)==len(F)+1
    return N,rows,obs,t,job,read,pins


def measured():
    n=18
    gates,f,v,L=locks(G,10)
    _,F=paired(n,gates)
    N,rows,obs,t,J,read,pins=receive(n,F,1841)
    assert (N,len(rows),t)==(7518,8486,1653)
    previous=PairClasses(n,J.H)
    for j,answer in enumerate(('NO','YES')):
        fixed,word=f|I,v|I|j*L
        g,w=read(fixed),read(word)
        physical=pins(fixed,word)
        assert physical=={338:1,1501:1,4757:1,7098:0,4393:j,1653:0}
        assert J.node(g,w)==('SPLIT',read(A|B),g,w)
        assert up(obs.H,g,w)==(g,w)
        stats={}
        ans,x=sparse(N,rows,physical,1,log=stats)
        assert ans==answer and stats['SPLIT']==stats['depth']==1
        assert stats['NO']==2-j
        assert (x is not None)==bool(j)
        if x is not None:
            assert all(x[id]==b for id,b in physical.items())
            assert not any(value(N,x,row) for row in rows)
        assert previous.solve(3,f=g,v=w)[0]=='OPEN'
        assert previous.solve(4,f=g,v=w)[0]==answer
        assert (greedy(J.H,n,g,w) is not None)==bool(j)
        # Also grant trying each of the remaining names, even on the raw list.
        def failed(H):
            return [obs.variables[l] for l in raw.bits(((1<<n)-1)^g)
                    if all(up(H,g|(1<<l),w|(b<<l)) is None for b in (0,1))]
        assert failed(obs.H)==([] if j else [6297,7105])
        assert failed(J.H)==([] if j else [544,5467,6297,7105])
        print('physical',N,len(rows),physical,ans,stats)
    try:
        sparse(N,rows,{338:1},1)
    except ValueError as err:
        assert 'zero mask' in str(err)
    else:
        raise AssertionError('missing mask')


def majority_print():
    graph=compact_majority()
    check(graph)
    immunity(graph)
    _,F=graph.lists()
    i,s=graph.pins
    a,b=graph.sides
    p,q,r=graph.paid
    N,rows,obs,t,J,read,pins=receive(graph.n,F,1843)
    assert (N,len(rows),t)==(167044,186643,68171)
    addresses=[obs.variables[read(j).bit_length()-1] for j in (i,s,a,b,p,q,r)]
    assert addresses==[3414,91879,43794,767,108314,164202,111859]
    root=read(i|s)
    assert J.node(root,root)==('SPLIT',read(a|b),root,root)
    V,E=columns(graph.n,J.H)
    assert len(V)==69 and rank(V)==rank(projection(E))==68
    previous=PairClasses(graph.n,J.H)
    arms=Arms(graph.n,J.H)
    points=[[],[]]
    for j in (0,1):
        g,w=read(i|s|a),read(i|s|a*j)
        assert not up(J.H,g,w)[0]&read(p|q|r)
        assert J.pinned(0,g,w)[0]=='OPEN'
        assert previous.solve(4,f=g,v=w)[0]=='OPEN'
        assert greedy(J.H,graph.n,g,w) is not None
        assert arms.trial(3,fixed=g,value=w)[0]=='YES'
        stats={}
        ans,x=sparse(N,rows,pins(i|s|a,i|s|a*j),1,log=stats)
        assert ans=='YES' and stats['SPLIT']==1 and x[addresses[2]]==j
    all_controls=i|s|p|q|r
    for y,z in enumerate(graph.words()):
        expected=int(y.bit_count()>=2)
        f,v=read(all_controls),read(z&all_controls)
        assert J.pinned(0,f,v)[0]=='YES'
        assert J.pinned(0,f|read(a),v|(1-expected)*read(a))[0]=='NO'
        # Check every selected point on the actual raw pins and original rows.
        x=obs.lift(read(z))
        assert all(x[w]==bit for w,bit in pins(all_controls,z).items())
        assert not any(value(N,x,row) for row in rows)
        assert x[addresses[2]]==expected
        u=sum(x[w]<<j for j,w in enumerate(addresses[4:]))
        assert u==y
        points[expected].append(1|u<<1)
    assert [rank(X) for X in points]==[4,4]
    print('measured majority',N,len(rows),addresses,points)


if __name__=='__main__':
    no_pins()
    all_pins()
    growing()
    measured()
    majority_print()
