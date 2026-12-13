"""Compare failed moments, a verified assignment and the physical split.

The large tests score every source clause. The two-call test on the
one-bit projection uses the archived shortened layout, not an expanded
d=20 matrix. See the proof for the full guard and its clock.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from fractions import Fraction as F
from hashlib import sha256
from math import comb,prod

import numpy as np

from odd_prefixes_on_public_sat_selector_moments import (
    public,hub_cells,eliminate,extract,unrestricted,holds,losses)
from check_a_majority_of_misleading_prism_syndrome_layers import rows_of,syndrome
from check_protected_offsets_by_full_binary_prism_tensors import gate_space
from check_public_pairs_after_omitting_one_binary_form import decoder,build,mask
from check_sparse_public_starts_and_the_last_decodable_selector_cell import (
    public_tables,product_pivots,raw)
from sparse_public_pivots_for_a_first_verified_prism_pair import (
    chart,local_pivot,public_word)
from verifying_a_public_pair_without_a_supplied_lift import verify_pair,split,xor


def rows(pads,bad=1,bit=0):
    """A positive literal on variable |h| fails when bit=0."""
    h=1-2*bit
    r=np.empty((4+bad+5*pads,3),dtype=np.int32)
    r[:4]=[(-h,x,y) for x in (2,-2) for y in (3,-3)]
    for i in range(bad):
        q=4+2*i
        r[4+i]=(h,-q,-q-1)
    q=4+2*bad+4*np.arange(pads,dtype=np.int32)
    for i,(t,a,b) in enumerate([(0,q+2,q+3),(1,q,q+2),(1,-q,-q-2),
                                 (1,q+1,q+3),(1,-q-1,-q-3)]):
        r[4+bad+i::5]=np.column_stack((np.full(pads,h if t else -h),a,b))
    return r


def raw_controls():
    # Compare every live singleton, pair and triple count via an independent
    # elimination of the uncompressed equations in the two published orders.
    tally=Counter()
    for first,second,rev in product((1,-1),(1,-1),(False,True)):
        clauses=[(first,first*2,first*3),(second*4,second*5,second*6)]
        blocks,bad=gate_space(clauses)
        ref=raw(blocks,bad,3,rev)
        f=eliminate(clauses,3,rev)
        L=sum(map(len,blocks))
        live={tuple(sorted(set(t))) for t in combinations_with_replacement(range(L),3)
              if f(tuple(sorted(set(t))))}
        assert (len(live)+1)==ref[-1]
        assert min(v for v in range(L) if f((v,)))==ref[1]
        ans,steps=extract(clauses,3,f)
        if ans is not None:
            w,path=ans
            assert all(holds(c,w) for c in clauses)
            assert len(path)==steps-1
        tally[bool(ans),steps]+=1
        print("uncompressed",first,second,rev,ref[-1],ans)
    no=[tuple(s*i for i,s in enumerate(t,1)) for t in product((-1,1),repeat=3)]
    assert unrestricted(no,2)==(None,0)
    print("uncompressed returns",tally,"opposite 8 corners refuse")


def short_control():
    for b in (0,1):
        a=rows(1,1,b)
        assert chart(a) is None
        cells=list(hub_cells(a))
        (_,positive),(_,split_cell)=cells
        assert (positive.pivot,split_cell.pivot)==(7,7)
        assert split_cell.base[0]==(1,1,0,0)
        # Order of *actual first separating record*. Swapping to variable
        # tuple lex changes which list, even on the same written formula.
        ds=tuple(tuple(sorted(c.domain,key=lambda w:w[-2:])) for _,c in cells)
        assert len(local_pivot(tuple(sorted(ds[1])),False))==1
        assert set(local_pivot(ds[1],False))==set(split_cell.domain[:3])
        for rev in [False,True]:
            assert product_pivots(ds,3,rev,False)==9
            assert product_pivots(ds,3,rev,True)==1
        # One linear form on two cells restricts to arbitrary functions
        # of each summand XORed. A cell-pair coefficient of the matrix is
        # exactly its surviving joint atom.
        cardinalities=Counter()
        for f in product(range(2),repeat=6):
            live=[(i,j) for i,j in product(range(3),repeat=2) if f[i]^f[3+j]]
            cardinalities[len(live)]+=1
        assert 1 not in cardinalities
        w,data=public(a,d=3)
        assert data["bad"]==1 and data["loss"]==0 and data["visits"]==2
        assert len(data["path"])==1 and tuple(w[-4:])==(1,1,0,0)
        assert all(holds(c,w) for c in a)
        print("two cells",b,sorted(cardinalities.items()),data)
        a=rows(0,1,b)
        h=1-2*b
        no=np.concatenate([a,np.array([(h,4,5),(h,4,-5),(h,-4,5)],dtype=np.int32)])
        assert public(no)[0] is None
        assert public(no[:3])[0] is None
        assert public_word(no) is None


def occupancy_rank(n,k):
    return sum(comb(n,j)*2**j for j in range(min(n,k)+1))


def connected():
    for n in (10,18,19):
        r=rows(0,n)
        w,data=public(r,breadth=0)
        assert data["bad"]==n
        assert (w is None)==(n>18)
        if w is not None:
            assert data["loss"]==0 and len(data["path"])==n
            assert all(holds(c,w) for c in r)
        assert public_word(r) is not None
        print("constrained",n,occupancy_rank(n,1),occupancy_rank(n,10),data["visits"])
    # Directly force the full tree on the first failed length.
    w,data=public(rows(0,19))
    assert w is None and data["visits"]==sum(3**min(i,9) for i in range(19))
    print("full failed tree",data["visits"])
    d=20
    p=prod(F(63,64)*(1-F(1,1<<j)) for j in range(1,d+1))
    c=F(63,64)*649*p/(1+1298*p)
    assert c>F(49,100)
    print("contraction refusal gives density >",float(c))
    for b in (0,1):
        # Negative and positive hub numbering. No chart sent to the producer.
        n=1<<(d-2)
        r=rows(n-1,1,b)
        w,data=public(r)
        assert len(r)==5*n and len(w)==4*n+2
        assert data["counts"]=={3:n} and data["bad"]==1
        assert data["visits"]==2 and data["loss"]==0
        assert tuple(w[1:6])==(b,0,0,0,0)
        assert np.all(w[6:].reshape(-1,4)==np.array([1,1,0,0]))
        # Independent scalar literal loop and the two projected counts.
        assert all(holds(c,w) for c in r)
        assert losses(r,w)==0
        print("complete source",b,len(r),len(w)-1,data,sha256(w[1:].tobytes()).hexdigest(),
              flush=True)
        yield int(w[1])


def physical(bits):
    # The first live field channel is the projection to the two records
    # of the hub. This fixed tiny layout allows either Boolean input.
    dec=decoder()
    for sign in (0,1):
        model=build(dec,sign,False)[0]
        rows_=rows_of(model)
        shift=bytearray(model.size)
        for i in model.ones:
            shift[i]=1
        legal=public_tables(model,dec,rows_,shift)
        for b in bits:
            i,j,k=(1-b,0,b)
            assert (i,j,k) in legal
            dense=dec.affine.encode(dec.affine.outer.words[i+2*j,j+2*k])
            left=split(model,[i for i,x in enumerate(dense) if x])
            right=xor(left,model.lift(mask(dense)))
            start=syndrome(rows_,np.frombuffer(left,dtype=np.uint8))
            assert xor(start,shift)==bytearray(syndrome(rows_,np.frombuffer(right,dtype=np.uint8)))
            ok,l,r=verify_pair(model,dec,shift,start)
            assert ok and (l[0]^r[0])==sign^(1-b)
            assert max(sum(left),sum(right))<=model.t
            print("shortened hub",sign,b,model.size,model.t,sum(left),sum(right),l,r,flush=True)


if __name__=="__main__":
    raw_controls()
    short_control()
    physical(tuple(connected()))
