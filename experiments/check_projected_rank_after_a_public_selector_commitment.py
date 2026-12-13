"""Signed proper clauses and full-coordinate controls for both public pin sizes."""
from collections import Counter
from itertools import product,combinations
from random import Random

from check_correlated_targets_on_public_selector_buckets import problem
from check_guarded_clause_slots_for_public_affine_hashes import guarded
from check_odd_prefixes_before_generating_a_public_pair import physical
from compressed_public_address_on_a_verified_sat_assignment import Selector
from local_prime_equations_for_a_first_public_prism_pair import pins,reduce_rows
from near_uniform_protected_syndromes_by_affine_sampling import Field
from pinning_public_field_lists_through_all_selector_slots import FiberPins
from public_branch_dimensions_at_both_settings_of_a_selector_bit import (
    greedy,held,identify,root_steps,sizes,smallest)


def make(specs,q,seed):
    """Each (p,s) has p leaves on side zero and s on side one."""
    rows=[tuple((j+1)*z for j,z in enumerate(bit))
          for bit in product((1,-1),repeat=3) if -1 in bit]
    names=[1,2,3]
    def new():
        names.append(len(names)+1)
        return names[-1]
    def mode():
        r=new()
        pigeons=[]
        for _ in range(q+1):
            p=r
            colors=[]
            for _ in range(q-1):
                x,y=new(),new()
                rows.extend(((1,-x,p),(1,-y,p),(1,-x,-y),(-p,x,y)))
                colors.append(x)
                p=y
            pigeons.append(colors+[p])
        for group in zip(*pigeons):
            rows.extend((1,-x,-y) for x,y in combinations(group,2))
        return r
    roots=[]
    for a,b in specs:
        m=mode()
        roots.append(m)
        for t in (0,1):
            for _ in range((a,b)[t]):
                i=mode()
                rows.append((1,m if t else -m,-i))
    rng=Random(seed)
    perm=names.copy()
    rng.shuffle(perm)
    gauge={i:v*rng.choice((-1,1)) for i,v in zip(names,perm)}
    def switch(row):
        C=[gauge[abs(x)]*(1 if x>0 else -1) for x in row]
        rng.shuffle(C)
        return tuple(C)
    rng.shuffle(rows)
    return (tuple(map(switch,rows)),{abs(x):int(x<0) for x in gauge.values()},
            tuple(gauge[x] for x in roots))

def switches(m):
    group=[(18*k,18*k+1) for k in range(m+1)]
    groups=[]
    for k,g in enumerate(group):
        groups.append(g)
        groups.extend(tuple(g[1]+1+j*4+b for b in range(4)) for j in range(4))
    def conflict(i,j):
        a,b=i%18,j%18
        on=lambda x:x==1 or x>=2 and x%4!=1
        if i//18!=j//18:
            return i<18 and on(a) and on(b)
        if b>=2:
            if a<2:
                return on(a)!=on(b)
            return on(a)!=on(b) or on(a) and a%4==b%4
        return False
    return FiberPins(groups,conflict,2)


def compact():
    c=problem(4)
    assert sizes(c,{},[1])=={1:(0,12)}
    for n in (0,1,2,3):
        P=switches(n)
        roots=list(range(1,P.length,18))
        small=sizes(P,{},roots)
        assert small[1]==(9*n,8)
        assert all(small[j]==(9*n,9*n-1) for j in roots[1:])
        print("whole-slot central, leaves",small)
    for sign in (0,1):
        inner,_,_,_,_,_,_=guarded(sign,1)
        # Exact pin-zero propagation on the parent test. Pin one
        # has the four independent freedom directions of b5cb35cb.
        a,b=[reduce_rows(inner.rows,pins(inner.rows)|{1:i}) for i in (0,1)]
        assert a[0]==inner.genuine() and not a[1]
        assert (len(b[0]),len(b[1]))==(4,946)
        print("parent source",sign,inner.n,len(inner.rows),len(a[0]),len(b[0]))


def local_witnesses(q,k):
    # Encoded color vectors for one pinned owner & q other owners. Use a
    # common anchor everywhere else. One further owner can move at a time.
    def bit(i,c):
        return 1<<(q*i+c)
    for a in range(k):
        for b in range(q):
            if b==a:
                continue
            ref=bit(0,a)+sum(bit(i,b) for i in range(1,q+1))
            yield ref
            for j in range(1,q+1):
                for c in range(q):
                    if c!=a and c!=b:
                        yield ref^bit(j,c)^bit(j,b)


def census(q):
    from pinning_public_field_lists_through_all_selector_slots import basis
    dims={}
    for k in range(1,q+1):
        rows=local_witnesses(q,k)
        first=next(rows)
        dims[k]=len(basis(x^first for x in rows))
        assert dims[k]==k-1+q*(q-1-int(k==1))
    return dims


def compare(a,b,q,seed,dims):
    C,truth,(c,)=make([(a,b)],q,seed)
    assert all(held(r,truth) for r in C)
    constants,(s,)=identify(C,2)
    assert c==s.root and Counter(s.side.values())==Counter({0:a,1:b})
    offers=s.offers()
    roots=offers[abs(c)][::1 if c>0 else -1]
    assert roots==(a*q*q,(b+1)*q*q-1)
    assert set(offers)|set(constants)==set(truth)
    # Independently span the local pinned cells, then maximize over
    # compatible controller states and join their affine hulls.
    for x,(m,k) in s.size.items():
        for bit in (0,1):
            ranks=[]
            for t in (0,1):
                if m==s.root and ((bit and not t) or (not bit and k==q and t)):
                    continue
                if m!=s.root and bit and s.side[m]!=t:
                    continue
                allowed=k if bit else q-k
                r=(dims[allowed if m==s.root else q] if t else 0)
                for leaf,enabled in s.side.items():
                    if t!=enabled:
                        continue
                    if leaf!=m:
                        r+=dims[q]+1
                    elif allowed:
                        r+=dims[allowed]+int(not bit)
                ranks.append(r)
            # The controller states vary on disjoint coordinates apart
            # from common constants. Their affine hull joins both spans.
            assert offers[abs(x)][bit^(x<0)]==sum(ranks)+len(ranks)-1
    trial=smallest(offers)
    sizes_=[len(reduce_rows(C,constants|{abs(c):int(t^(c<0))})[0]) for t in (0,1)]
    ans,path=root_steps(C,2)
    assert path==[(trial[1],trial[2],trial[0])]
    if a==0:
        assert ans==truth and trial[0]==0 and sizes_[0]==len(truth)
    else:
        assert a>=b+2 and b>=2
        assert ans is None and trial[0]==b*q*q+q*(q-2)-1
        assert all(pair[truth[v]]>trial[0] for v,pair in offers.items())
        assert sizes_[1]>sizes_[0]
    print("star",a,b,"clauses/sites",len(C),len(truth),"central",roots,
          "global",trial,"propagation",sizes_,flush=True)
    return C,truth

def controls():
    from check_interleaved_public_pivots_and_the_ternary_charge import direct_closure
    for sign in (-1,1):
        word,path=greedy(((1,2,-3),(-1,sign*2,-3)),2)
        assert word is not None and path
        print("full signed traversal",sign,word,path)
    no=tuple(tuple(i*s for i,s in enumerate(t,1)) for t in product((-1,1),repeat=3))
    assert greedy(no,2)==(None,[])
    dims=census(12)
    print("one owner dimensions",dims)
    for a,b in [(0,2),(4,2),(10,8)]:
        C,truth=compare(a,b,12,1306,dims)
        if a:
            try:
                direct_closure(C)
            except ValueError as exc:
                # The existing cheap comparator reaches a contradiction
                # on both sides after its first, wrong, commitment.
                assert "empty" in str(exc)
            else:
                raise AssertionError("expected failed greedy propagation")
        else:
            assert direct_closure(C)==(truth,2)

    C,truth,roots=make([(0,2)]*3,12,1306)
    assert direct_closure(C)==(truth,6)
    got,trace=root_steps(C,2,256)
    assert got==truth and [r for v,b,r in trace]==[864,432,0]
    assert all(held(row,got) for row in C)
    print("three components",len(got),len(C),trace,flush=True)
    assert root_steps(C,20)==(None,[])  # too few colors for that chart
    assert root_steps(C[:-1],2)==(None,[])
    assert root_steps(C+(C[0],),2)==(None,[])
    # Check one live line of each full guard after a literal solution
    # using the archived address routine in 4a6b7be9.
    field=None
    for sign in (0,1):
        model=Selector(got,C,sign)
        assert (model.d,model.m,model.Q)==(20,649,1<<38)
        if field is None:
            field=Field(model.Q)
            assert field.modulus==274877907043
        start=[0,1]*19+[2]
        direction=[0]*39
        direction[1]=1
        a=model.evaluate(field,2)
        b=model.dense(field,start,direction,7)
        assert a and b and b==field.eval([a if i%2==0 else 0 for i in range(649)],7)
        h=b&-b
        h=min(h,field.rotation(h),field.rotation(field.rotation(h)))
        triple,lead,stitch=model.address_rows(field,start,direction,7,h)
        assert sum(triple)==2 and any(lead) and lead==stitch
        print("full public line",model.labels,sign,a,b,h,triple,lead,stitch,flush=True)
    # Project the actual signed controller bits to the small hub where
    # every clause of the two endpoint checks can be traversed.
    bits={got[abs(i)] for i in roots}
    assert bits=={0,1}
    physical(sorted(bits))


if __name__=="__main__":
    compact()
    controls()
