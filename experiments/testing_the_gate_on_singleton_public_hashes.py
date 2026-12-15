"""Seeded physical listing and exact corank controls at critical width."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from a_rank_gate_for_postselected_binary_requests import (
    corank, dual, parity, projected, rank, suppress, third,
)
from listing_one_hot_survivors_at_a_fixed_binary_width import (
    chart, cost, public_list, query, rotate, works,
)
from one_hot_hashes_at_a_given_right_side import HashBody, lift, public_rows, verify


def signed_body(k):
    flip=285
    terms=[]
    for i in range(k):
        for x in range(8):
            if (x ^ ((flip >> (3*i)) & 7)).bit_count()!=1:
                terms.append(tuple((-1)**(x >> j & 1)*(1+3*i+j) for j in range(3)))
    p=HashBody(3*k, terms)
    W=sorted(flip ^ sum(1 << (3*i+j) for i,j in enumerate(T))
             for T in product(range(3),repeat=k))
    assert W==[x for x in range(1 << p.names) if p.verified(x)]
    return p,W


def local():
    k=1
    comparisons=0
    for i,u,v in product(range(3),range(8),range(8)):
        # Gram entry = both differences from the selected point multiplied
        # and added, independently of any reference vertex.
        scalar=lambda a,b: (a >> b & 1) ^ (a >> i & 1)
        expected=sum(scalar(u,j)*scalar(v,j) for j in range(3))%2
        for P in permutations(range(3)):
            a,b=projected([u*2,v*2],(P,))
            h=third(1 << i,(P,),0)
            assert parity(dual(a,h,k)&b)==expected
            comparisons+=1
    assert {dual(h,3,1) for h in range(4)}==set(range(4))
    for h,g in permutations((1,2,3),2):
        assert len({dual(x,h,1)^dual(x,g,1) for x in range(4)})==4
    print("one block covariance",comparisons)


def exhaustive(A,h):
    tally=Counter()
    # All effective rank-one increments. Every raw row has exactly
    # 2^5 representatives per effective value, absorbed by the offset.
    for r in range(1024):
        for mask in range(128):
            G=tuple(a ^ (r if mask >> i & 1 else 0) for i,a in enumerate(A))
            z=corank(G,h,5)
            assert z>=1
            tally[z]+=1
    print("all effective changes",sum(tally.values()),sorted(tally.items()))


def physical():
    p,W=signed_body(5)
    blocks,flip=chart(p)
    rows=(2,16,129,2048,4096,16384,32768)
    B=len(rows)
    y=4948
    A=projected(rows,blocks)
    h=third(y,blocks,flip)
    assert h==1023 and rank(A)==B and corank(A,h,5)==3
    assert [x for x in W if works(rows,x)]==[y]
    exhaustive(A,h)
    print("layout",p.names,p.n,len(p.base),"all labels",len(W),"word",y)
    body=public_rows(p,None,(0,)*p.prefix)[0][p.mark:]
    blank=(0,)*(p.q-1-B)
    seed=18881
    reps=48
    for z in (0,1):
        mask=1 << 1
        target=p.history(B,6,rows+blank,mask,z)
        pair=public_rows(p,None,target)
        actual=lift(p,target,rows,mask,z,y,pair)
        assert actual and actual[1]==z
        assert not verify(p,target,1-z,pair[1-z],p.complete(target,1-z,[y]))
        for shield in (False,True):
            count=Counter()
            rng=Random(seed+z)
            # Replay the listing coins independently for verification only.
            check=Random(seed+z)
            projected_plant=[]
            for _ in range(reps):
                rot=check.getrandbits(8)
                if rot>=len(W):
                    rot=0
                C=[check.getrandbits(1) for _ in rows]
                R=[check.getrandbits(p.names)]
                for g in range(2):
                    projected_plant.append((query(rows,blocks,flip,rot,C,R,g),
                        rotate(y^flip,blocks,rot)^flip,g==parity(R[0]&y)))

            def numbered(trials):
                pins=tuple(a-1 for i,a,b in trials[0][:p.prefix])
                raw=tuple(sum(pins[2*p.width_bits+j*16+i] << i for i in range(16))
                          for j in range(B))
                assert p.history(B,4,raw+blank,0,0)==pins
                for b,t in enumerate(trials):
                    assert t[:p.mark]==tuple((i,x+1,x+1) for i,x in enumerate((*pins,b)))
                    assert t[p.mark:]==body
                # The decoder's search uses only the received public query.
                candidate=None
                for x in W:
                    if not works(raw,x):
                        continue
                    if shield and suppress(raw,blocks,flip,x,1) is None:
                        continue
                    candidate=x
                    break
                expect,x,right=projected_plant[count["calls"]]
                assert raw==expect
                count["calls"]+=1
                survives=works(raw,x)
                assert survives or not right
                assert not survives or suppress(raw,blocks,flip,x,1) is None
                count["right" if right else "redundant" if survives else "lost"]+=1
                count["decline" if candidate is None else
                      "hit" if candidate==x else "stale"]+=1
                return candidate

            out=public_list(p.names,pair,numbered,F(1,32),F(1,8),rng,caps=(1,reps))
            assert count["calls"]==2*reps
            assert out==([] if shield else [actual])
            print("z shield",z,shield,sorted(count.items()))
    ell,J=cost(len(W),B,F(1,32),F(1,8))
    print("full proof caps",ell,J,J*(1<<ell))


def all_fibers():
    rng=Random(1897)
    # Uniform binary coefficients on the two difference columns. The first
    # vertex of each triple is the origin, with right sides translated.
    for k,total in ((7,20),(9,8)):
        B=(3**k).bit_length()-1
        words=[sum(d << (2*i) for i,d in enumerate(v)) for v in
               product((0,1,2),repeat=k)]
        hist=Counter()
        bad=0
        for _ in range(total):
            A=[rng.getrandbits(2*k) for _ in range(B)]
            if rank(A)!=B:
                bad+=1
                continue
            # Kernel via echelon-free brute force for this small control.
            K=[]
            for v in range(1,1<<(2*k)):
                if all(not parity(v&r) for r in A) and rank(K+[v])>len(K):
                    K.append(v)
                    if len(K)+B==2*k:
                        break
            assert len(K)+B==2*k
            shift=((1<<(2*k))-1)//3
            sides={x:sum(parity(x&r)<<i for i,r in enumerate(A)) for x in words}
            size=Counter(sides.values())
            for x,b in sides.items():
                h=x^(3*shift)
                h_inv=((h&shift)<<1) ^ ((h>>1)&shift)
                H=corank(A,h,k)
                assert H==corank(K,h_inv,k)
                hist[H,size[b]==1]+=1
        assert hist[3,True]
        print("all sides",k,"rejected matrices",bad,sorted(hist.items()))


if __name__=="__main__":
    local()
    physical()
    all_fibers()
