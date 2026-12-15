"""Compare every actual plane on short affine graphs and both signed masks."""
from fractions import Fraction as F
from itertools import combinations, product

from a_retained_plane_before_the_affine_endpoint import (
    certificate, cleanup, isolated, sparse_example,
)
from coded_affine_filters_on_whole_hybrid_graphs import rank
from forced_power_readings_before_a_new_linear_constraint import graph
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from the_empty_half_of_a_committed_affine_graph import affine_path, bias, parity


def planes(d):
    return [sum(1<<i for i in ids) for ids in combinations(range(1<<d),4)
            if not ids[0]^ids[1]^ids[2]^ids[3]]


def checks():
    d=4
    N=1<<d
    P=planes(d)
    assert len(P)==140
    pcount=[0]*(1<<N)
    for plane in P:
        pcount[plane]=1
    for i in range(N):
        for x in range(1<<N):
            if x>>i&1:
                pcount[x]+=pcount[x^(1<<i)]
    rows=tuple(range(N))
    W=graph(d,rows)
    field=Alphabet(d+len(rows))
    tags=[field.tag(x,(d+len(rows)).bit_length()**2-1) for x in W]
    assert rank(tags)==N
    tight=planes_only=extra=0
    for T,q in enumerate(pcount):
        selected=[i for i in range(N) if T>>i&1]
        m=len(selected)
        energy=sum(sum((T>>(x^z))&1 for x in selected)**2 for z in range(N))
        assert energy==24*q+3*m*m-2*m and energy*N>=m**4
        if not m:
            continue
        r=rank(2*W[i]+1 for i in selected)
        assert rank(tags[i] for i in selected)==m
        delta=(1<<(m-r))-1
        assert delta>=q
        tight+=delta==q
        extra+=q>0 and m>4
        planes_only+=q>0 and m==4
    print("sets, equality, planes alone, extra survivors",len(pcount),tight,planes_only,extra)


def conditioned():
    d=4
    for rows in (tuple(range(16)),tuple(range(16))*25+(1,1,1,3,9)):
        layers=affine_path(d,rows)
        e=bias(d,rows)
        assert e<F(1,80)
        tested=extras=0
        for j,layer in enumerate(layers[:3]):
            s=1<<(d-j)
            for P in planes(d):
                prob=sum(v for R,v in layer.items() if R&P==P)
                ideal=F(s*(s-1)*(s-2),16*15*14)
                assert prob>=(1-18*e)**j*ideal
                if not e:
                    assert prob==ideal
                tested+=1
                for z in range(16):
                    if P>>z&1:
                        continue
                    combined=sum(v for R,v in layer.items() if R&P==P and R>>z&1)
                    bound=((1+36*e)/(1-18*e))**j*F(s-4,12)
                    assert combined<=prob*bound
                    if not e:
                        assert combined==prob*bound
                    extras+=1
        print("unconditional planes, conditional fifth points",e,tested,extras)


def beyond():
    d=6
    W=graph(d,(1,2,4,8,16,32,63))
    tags=[Alphabet(13).tag(x,15) for x in W]
    P=planes(d)
    for m in (4,5,8,12,16,20,24,28,29,30,31,32,40,48,60,64):
        X=range(m)
        raw=rank(2*W[i]+1 for i in X)
        actual=rank(tags[i] for i in X)
        Q=sum(p<1<<m for p in P)
        assert F(2,1<<raw)-F(2,1<<actual)>=F(2*Q,1<<m)-F(2,1<<30)
    print("long set, planes, raw and power rank",m,Q,raw,actual)


def physical():
    # Three free positions. The fourth original position is an affine copy.
    d=3
    used=0
    for r in (3,5):
        rows=(r,)
        W=graph(d,rows)
        plane=[i for i in range(8) if parity(i&r)==0]
        assert len(plane)==4
        # W[i]'s high bit equals parity(i&r).
        eq=[]
        axes=[i for i in range(3) if r>>i&1]+[3]
        for x in range(8):
            if parity(x):
                eq.append(tuple((-1)**(x>>j&1)*(i+1) for j,i in enumerate(axes)))
        for more in (0,1,3):
            T=plane+[i for i in range(8) if i not in plane][:more]
            old=[W[i] for i in T]
            clauses=eq+[tuple((-1)**(i>>b&1)*(b+1) for b in range(3))
                        for i in set(range(8))-set(T)]
            p=HashBody(4,clauses)
            assert set(old)=={i for i in range(16) if p.verified(i)}
            tags=[p.field.tag(x,p.t) for x in old]
            coords=[]
            vectors=[]
            for j in range(p.D):
                v=sum(((x>>j)&1)<<i for i,x in enumerate(tags))
                if rank(vectors+[v])>len(vectors):
                    coords.append(j)
                    vectors.append(v)
            assert len(coords)==len(old)
            raw=rank(2*x+1 for x in old)
            answers=[0]*4
            core=public_rows(p,None,(0,)*p.prefix)[0][p.mark:]
            for z,c in product((0,1),range(1<<len(coords))):
                h=sum((c>>i&1)<<j for i,j in enumerate(coords))
                expected=[parity(h&x)^z for x in tags]
                answers[sum(1<<b for b in set(expected))]+=1
                if c in (0,1,2**len(coords)-1):
                    seed=p.history(0,4,[0]*(p.q-1),h,z)
                    for x,b in zip(old,expected,strict=True):
                        for marker in (0,1):
                            pair=tuple((i,1+v,1+v) for i,v in enumerate(seed+(marker,)))+core
                            assert verify(p,seed,marker,pair,p.complete(seed,marker,[x]))==(marker==b)
                            used+=1
            assert answers[1:3]==[2,2]
            print("four bits",r,p.n,len(core),len(old),raw,len(coords),answers)
    print("checked marked completions",used)


if __name__=="__main__":
    certificate()
    assert cleanup(8192)>F(901,20000)
    for j in range(3,65):
        assert isolated(1<<j)>F(1,2520)
    sparse_example()
    checks()
    conditioned()
    beyond()
    physical()
