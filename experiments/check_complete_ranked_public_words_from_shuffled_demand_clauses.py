"""Reconstruct full signed assignments, both public lines and one short print.

Only a tuple of shuffled signed triples enters the assignment producer.
The planted data are consulted independently afterward.
"""
from functools import cache
from math import comb,factorial,perm
from sys import argv

from a_first_public_pair_by_completing_an_unmarked_demand_sum import Unmarked,public,addresses
from check_odd_prefixes_before_generating_a_public_pair import physical
from compressed_public_address_on_a_verified_sat_assignment import Selector
from near_uniform_protected_syndromes_by_affine_sampling import Field
from normalized_cubic_slices_on_a_signed_three_sat_input import direction,holds
from random import Random
from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from two_injections_for_growing_cubic_charge_demands import Injections

def print_source(n,sign,seed=1322,switched=True):
    p=Injections(sign,(n-13)//2) if n>14 else Demands(sign,spread=None if n==13 else n)
    rng=Random(seed)
    names=list(range(1,p.n+1))
    rng.shuffle(names)
    if switched:
        names=[-x if rng.randrange(2) else x for x in names]
    names=[0]+names
    rows=[]
    for r in p.rows:
        a=[names[abs(i)] if i>0 else -names[-i] for i in r]
        rng.shuffle(a)
        rows.append(tuple(a))
    rng.shuffle(rows)
    return tuple(rows),names,p

def direct(rows):
    from check_interleaved_public_pivots_and_the_ternary_charge import direct_closure
    try:
        answer,count=direct_closure(rows)
    except ValueError as exc:
        if "empty" not in str(exc):
            raise
        return "contradiction"
    return (len(answer),count)


def affine(rows):
    from local_prime_equations_for_a_first_public_prism_pair import affine_step
    out={}
    for prime in (2,3):
        fixed,left=affine_step(rows,prime,integral=True)
        out[prime]=(len(fixed),len(left))
    return out


def score(word,p,names):
    assert len(word)==p.n
    assert set(word)==set(map(abs,names[1:]))
    bits={i:word[abs(x)]^int(x<0) for i,x in enumerate(names) if i}
    assert all(holds(r,bits) for r in p.rows)
    x=[bits[i] for i in range(6,p.last)]
    b=bits[2]
    assert (sum(x)+b+p.k)%15==0
    control=p.control(b,x)
    if isinstance(p,Injections):
        pos={}
        for t,lits in p.edge_bits.items():
            j,=[i for i,v in enumerate(lits) if bits[v]]
            pos[t]=j
        assert len(set(pos.values()))==2*p.size
        assert all(x[i]==t[0] for t,i in pos.items())
        control=p.decorate(b,x,pos)
    flows={}
    for q in (3,5):
        flow={}
        for e in p.edges:
            j,=[i for i,v in enumerate(p.real[q,e]) if bits[v]]
            flow[e]=j
        for vertex,edges in p.inc.items():
            value=sum(direction(vertex,e)*flow[e] for e in edges)
            assert (value-control.get(p.pin.get(vertex),0))%q==0
        flows[q]=flow
    raw=p.full(control,flows)
    raw.update({v:bits[v] for segment in p.frees for v,_ in segment})
    assert raw==bits
    return b,sum(x)


@cache
def field(Q):
    f=Field(Q)
    assert Q==1<<38 and f.modulus==274877907043
    return f


def lead(model):
    # The equality test uses actual half-chain row pairs, reversing
    # the 3-cycle in each orbit to read every basis functional.
    F=field(model.Q)
    start=[0,1]*19+[2]
    diff=[0]*39
    assert (model.d,model.m,model.B)==(20,649,1<<3040)
    value=0
    for i in range(0,F.width,2):
        h=1<<i
        hs=(h,F.rotation(h),F.rotation(F.rotation(h)))
        k=min(hs)
        triple,a,b=model.address_rows(F,start,diff,0,k)
        assert a==b and triple==(a[0],a[1],a[0]^a[1])
        orbit=(k,F.rotation(k),F.rotation(F.rotation(k)))
        for j in (i,i+1):
            value|=triple[orbit.index(1<<j)]<<j
    assert model.evaluate(F,0)==1 and model.evaluate(F,2)==value and value
    diff[1]=1
    b=F.eval([value if i%2==0 else 0 for i in range(649)],7)
    h=b&-b
    h=min(h,F.rotation(h),F.rotation(F.rotation(h)))
    triple,x,y=model.address_rows(F,start,diff,7,h)
    assert sum(triple)==2 and any(x) and x==y
    # The full print is priced by the known exact-support inequality.
    B=model.B
    assert 649*B**3*8 < (1<<21)*B**3 and 3000*B**2*128<=B**3
    return (value,b,triple)


def run(n,bit,lines=False):
    C,names,p=print_source(n,bit)
    u=Unmarked(C)
    assert u.marker==abs(names[1]) and u.offset==abs(names[p.last])
    assert set(u.sites)==set(map(abs,names[6:p.last]))
    assert all((u.reverse[i]==u.reverse[j])==((names[a]>0)==(names[b]>0))
               for a in p.source for b in p.source
               for i,j in [(abs(names[a]),abs(names[b]))])
    k=0 if n<15 else (n-13)//2
    extra=sum(map(len,p.frees))
    f=len(p.edges)-len(p.adj)+1
    assert u.nullity=={3:f,5:f} and len(u.dummy)==extra
    expected={(b,w):comb(n,w)*perm(w,k)*perm(n-w,k)
              for b in (0,1) for w in range(k,n-k+1) if (b+bit+w)%15==0}
    if k:
        assert expected=={(bit,k+13*bit):factorial(n)//factorial(13)}
    assert u.count==(sum(expected.values())*15**f)<<extra
    assert u.unrank(u.count) is None and u.unrank(-1) is None
    first=u.unrank(0)
    last=u.unrank(u.count-1)
    assert first!=last
    actual={}
    for sector,size in u.sectors.items():
        pair=score(u.lift(*sector),p,names)
        actual[pair]=size
        assert u.lift(sector[0],sector[1]+1) is None
        assert u.lift(*sector,size*u.multiplicity) is None
        seen=set()
        for j in (range(size) if size<=14 else (0,1,size//2,size-1)):
            word=u.lift(*sector,j)
            assert score(word,p,names)==pair
            seen.add(tuple(word[i] for i in u.sites))
        if size<=14:
            assert len(seen)==size
        else:
            assert len(seen)>=2
    assert actual==expected
    for z in (last,u.unrank(Random(41).randrange(u.count))):
        assert score(z,p,names) in expected
    print("received",n,bit,"sites rows",p.n,len(C),"flips",sum(i<0 for i in names),
          "marker",u.marker,"reversed controls",sum(u.reverse.values()),"field/dummy",f,extra,
          "count bits",u.count.bit_length(),"sectors",u.sectors,flush=True)
    if lines:
        enc=addresses(C)
        reports=[]
        for signed,model in enumerate(enc):
            a=lead(model)
            b=lead(Selector(last,C,signed))
            assert a[0]!=b[0]
            reports.append((model.labels,signed,a,b))
        print("full lines",reports,flush=True)
    return first[u.marker]


def impossible():
    # Force the physical copy to the wrong value without identifying
    # it in the API. This retains the two padded implications.
    for n in (13,14,43):
        C,names,p=print_source(n,1)
        trial=C+((-names[2],names[3],names[4]),)
        w=public(trial)
        if n==14:
            assert score(w,p,names)==(0,14)
        else:
            assert w is None and Unmarked(trial).count==0
        print("opposite copy",n,"word" if w is not None else "empty")
    assert public(()) is None
    assert public(((1,1,1),)) is None


if __name__=="__main__":
    if "prior" in argv:
        for n in (43,13,14):
            C=print_source(n,1)[0]
            got=affine(C)
            assert set(got.values())=={(4,{13:32654,14:32698,43:120954}[n])}
            print("affine",n,got)
    elif "propagation" in argv:
        for n in (43,13,14):
            C=print_source(n,1)[0]
            got=direct(C)
            assert got=="contradiction"
            print("propagation",n,got)
    elif "large" in argv:
        run(73,0)
    elif "negative" in argv:
        impossible()
    elif "physical" in argv:
        bits={run(43,b,True) for b in (0,1)}
        assert bits=={0,1}
        physical(sorted(bits))
    else:
        for n in (13,14):
            for b in (0,1):
                run(n,b)
