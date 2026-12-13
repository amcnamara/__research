"""An affine restriction on every actual signed guarded label, at order two.

Represent T(i,j) by B(row_i,row_j). Confirm every block, disagreement,
diagonal and hash bit with this single Gram representation. No pair calls
on this larger alphabet. The helper expansion adapts the field-pin check.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
from random import Random

from check_false_diagonals_at_the_public_guarded_field_slots import dot,inverse
from normalized_cubic_slices_on_a_signed_three_sat_input import holds
from pinning_public_field_lists_through_all_selector_slots import evaluate,locations
from rechecking_the_cubic_encoder_after_a_tentative_sat_pin import Pigeons,signed_injections


def guarded(forced,half):
    q=10  # d=2, up to four pigeons per pair of labels
    inner=Pigeons(forced,q,half,1)
    for x,j in inner.segments[0]:
        inner.rows[j]=(3,1,-x)
    outer=Pigeons(forced,q,half,0)
    values=outer.genuine()
    assert outer.rows[7]==(1,2 if forced else -2,3)
    # Reuse outer wire 2 as the public marker. Force it ONLY inside
    # guarded source clauses with the prescribed two padding variables.
    del outer.rows[7],outer.where[7]
    pad=outer.new(None),outer.new(None)
    values.update({pad[0]:0,pad[1]:1})
    offset=outer.n
    for owner in inner.owner[1:]:
        outer.new(owner)
    values.update({offset+j:b for j,b in inner.genuine().items()})
    shift=lambda x:x+offset if x>0 else x-offset
    clauses=[tuple(map(shift,row)) for row in inner.rows]
    clauses.extend((2 if forced else -2,s*pad[0],t*pad[1])
                   for s,t in product((-1,1),repeat=2))
    where=len(outer.rows)
    for a,b,c in clauses:
        v=outer.new(None)
        values[v]=int(not holds((a,),values))
        outer.put(None,(1,a,v))
        outer.put(None,(-v,b,c))
    assert all(holds(row,values) for row in outer.rows)
    names=outer.labels()
    changes=[]
    for x,j in inner.segments[0]:
        k=where+2*j+1
        h=-outer.rows[k][0]
        x+=offset
        assert outer.rows[k-1]==(1,offset+3,h)
        assert outer.rows[k]==(-h,offset+1,-x)
        i=2*(x-1)
        w=2*outer.n+7*k
        changes.append((i,i+1,w+4,w+6))
        for bit in (0,1):
            assert names[i+bit]=={x:bit}
            assert names[w+4+2*bit]=={offset+1:1,x:bit,h:1}
    return inner,outer,values,offset,where,names,changes


def gram(q):
    # Bits are the constant and the indicators of (pigeon,color).
    idx=lambda i,j:1+i*q+j
    B=[0]*(1+q*(q+1))
    def pair(i,j):
        B[i]|=1<<j
        B[j]|=1<<i
    pair(0,0)
    for i in range(q+1):
        pair(0,idx(i,0))
        pair(idx(i,0),idx(i,0))
        for j in range(i+1,q+1):
            for (a,b),m in signed_injections(2).items():
                if m%2:
                    pair(idx(i,a),idx(j,b))
    return B


def affine(record,variables,q):
    # Reduce each record on its full local support. All two-pigeon
    # tests are collision exclusions and the collision bit is zero.
    pairs=[(variables[i],b) for i,b in record.items()]
    owners=sorted({(j-1)//q for a,b in pairs for j in locations(a) if j})
    def hit(*colors):
        assignment=1|sum(1<<(1+q*i+j) for i,j in zip(owners,colors,strict=True))
        return int(all(dot(a,assignment)==b for a,b in pairs))
    if not owners:
        return hit()
    if len(owners)==1:
        return sum(hit(j)<<(1+q*owners[0]+j) for j in range(q))
    assert len(owners)==2
    g=[0]+[hit(0,j) for j in range(1,q)]
    f=[hit(i,1+(i==1))^g[1+(i==1)] for i in range(q)]
    g[0]=f[1]^hit(1,0)
    assert all(hit(i,j)==f[i]^g[j] for i in range(q) for j in range(q) if i!=j)
    return sum(x<<(1+q*i+j) for i,z in zip(owners,(f,g)) for j,x in enumerate(z))


def test(sign):
    inner,outer,values,base,where,names,changes=guarded(sign,1)
    q=inner.q
    variables=values.copy()
    variables[base+1]=1
    for i,x in inner.colors.items():
        variables[base+i]=x<<(1+q*inner.owner[i])
    for _,a,h in outer.rows[where::2]:
        variables[h]=variables[abs(a)]^int(a>0)
    masks=[affine(row,variables,q) for row in names]
    for flip in changes:
        assert [masks[i] for i in flip]==[1,0,1,0]
    B=gram(q)

    @cache
    def row(g):
        return evaluate(B,g)

    def verify(G):
        # The two block widths are two and seven. A difference in the
        # kernel of B is invisible in every remaining slot.
        for start,end,w in ((0,2*outer.n,2),(2*outer.n,len(G),7)):
            for k in range(start,end,w):
                assert row(evaluate(G[k:k+w],(1<<w)-1)^1)==0
        groups=defaultdict(set)
        for g,record in zip(G,names,strict=True):
            for i,b in record.items():
                groups[i,b].add(g)
        assert all(not dot(row(g),h) for i in variables
                   for g in groups[i,0] for h in groups[i,1])
        assert all(dot(row(g),g)==dot(row(g),1) for g in set(G))
        assert G[0:2]==[1,0] and G[2:4]==[1-sign,sign]
        return sum(dot(row(g),g)<<i for i,g in enumerate(G))

    rng=Random(1306)
    for _ in range(20):
        M=[rng.randrange(4) for _ in names]
        rank,S=inverse([evaluate(M,sum(1<<i for i in f)) for f in changes])
        if rank==2:
            break
    assert rank==2
    planes=[sum(((v>>j)&1)<<i for i,v in enumerate(M)) for j in range(2)]
    def apply_hash(G):
        return [evaluate(G,z) for z in planes]

    base_diag=verify(masks)
    assert base_diag>>(2*base+1)&1
    hist=Counter()
    for x in range(16):
        G=masks.copy()
        diag=base_diag
        for j in locations(x):
            for i in changes[j]:
                G[i]^=1
                diag^=1<<i
        y=evaluate(M,diag)
        residual=[a^((y>>k)&1) for k,a in enumerate(apply_hash(G))]
        for k,a in enumerate(residual):
            for j in locations(S(1<<k)):
                for i in changes[j]:
                    G[i]^=a
        assert apply_hash(G)==[y&1,y>>1]
        assert verify(G)==diag
        hist[y]+=1
    assert hist==dict.fromkeys(range(4),4)
    print("guarded",sign,"vars",outer.n,"clauses",len(outer.rows),
          "labels",len(names),"Gram",len(B),"false per target",hist)


if __name__=="__main__":
    for bit in (0,1):
        test(bit)
