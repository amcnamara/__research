"""Blind returns, all shared permutation laws and a fixed-incidence edit."""
from check_disagreement_of_adjacent_public_matching_charges import printed,holds
from check_equal_permutation_marginals_on_two_signed_charges import inspect
from paired_endpoints_at_two_public_charge_targets import PairedEnds,pair
from itertools import combinations,product,permutations
from collections import Counter,defaultdict
from math import prod


def circle(n,shift):
    return tuple((i,(i+j)%n) for i in range(n) for j in (0,1,shift))


def emit(t,tied,seed=1354):
    blocks=[list(range(7+3*i,10+3*i)) for i in range(len(t))]
    charts=[]
    n=len(t)//3
    for j,q in enumerate((3,5)):
        for v in range(n):
            s=[site for e,b in zip(t,blocks,strict=True) if e[j]==v for site in b]
            assert len(s)==9
            extra=([-1,-6] if v not in tied else [1,6]) if q==3 else [-1]
            charts.append((q,s+extra))
    return printed(blocks,charts,lambda a,b:a==1 or a==0 and b==0,seed)


def counts(t):
    n=len(t)//3
    options=[[e for e,(x,y) in enumerate(t) if y==v] for v in range(n)]
    grouped=defaultdict(list)
    for ids in product(*options):
        hist=Counter(t[e][0] for e in ids)
        if 2 not in hist.values():
            key=tuple(i for i in range(n) if hist[i]!=1)
            grouped[key].append(ids)
    return grouped


def edits(left,right,keys):
    hits=Counter()
    for a,b in zip(left,right,strict=True):
        diff=[x for x,y in zip(a,b) if x!=y]
        if diff:
            assert len(diff)==1 and set(a)-{diff[0]}==set(b)-{-diff[0]}
            hits[abs(diff[0])]+=1
    assert hits==keys


def test(n,shift,targets,masses):
    t=circle(n,shift)
    count=counts(t)
    lookup=Counter((len(s),len(p)) for s,p in count.items())
    for i in range(n+1):
        for k in combinations(range(n),i):
            if k not in count:
                lookup[i,0]+=1
    assert all(k%3==0 or not m for k,m in lookup)
    print("direct",n,shift,sorted(lookup.items()),flush=True)
    prior=None
    for tied,expected in zip(targets,masses,strict=True):
        assert len(count.get(tied,[]))==expected
        rows,planted=emit(t,tied)
        blocks,names,leaves,raw=planted
        model=PairedEnds(rows)
        if prior is not None:
            last,signed,flip,structure=prior
            assert names==flip
            changed=len(set(last)^set(tied))
            edits(signed,rows,Counter({abs(names[1]):6*changed,abs(names[6]):6*changed}))
            assert model.edges==structure
        prior=tied,rows,names,model.edges
        assert len(model.all_or_none)==len(tied)
        assert len(model.edges)==len(t) and prod(model.m.orders)==15**n
        p,length3=inspect(model,planted,3)
        q,length5=inspect(model,planted,5)
        assert len(p)==len(q)==6
        w=model.word()
        assert bool(w)==bool(expected)
        def decode(z):
            assert len(z)==len(names)-1 and all(holds(r,z) for r in rows)
            b={i:z[abs(x)]^int(x<0) for i,x in enumerate(names) if i}
            assert all(holds(r,b) for r in raw)
            want={i for i in range(len(t)) if b[leaves[i,0,0]]}
            assert tuple(sorted(want,key=lambda e:t[e][1])) in count[tied]
            return b
        if w:decode(w)
        if not tied:
            full=list(map(decode,model.joint_six()))
            assert len(full)==6
            for i in range(len(t)):
                def chosen(b):
                    return tuple(next(j for j in range(3) if b[leaves[i,h,j]])
                                 for h in range(3))
                assert Counter(map(chosen,full))==Counter(permutations(range(3)))
        print("actual",n,shift,tied,expected,len(names)-1,len(rows),length3,length5,
              "end",model.bit,"all",prod(model.m.orders),flush=True)


def physical_inputs():
    from check_complete_ranked_public_words_from_shuffled_demand_clauses import lead
    from check_odd_prefixes_before_generating_a_public_pair import physical
    markers=set()
    for n,shift,tied in ((4,2,()),(6,3,()),(6,2,tuple(range(6)))):
        clauses,(_,names,_,_)=emit(circle(n,shift),tied)
        signs=pair(clauses)
        assert signs
        markers.add(int(names[1]<0))
        for s,model in enumerate(signs):
            assert model.variables[2*abs(names[1])-1]==int(names[1]<0)
            print("both leads",n,shift,tied,s,model.labels,lead(model),flush=True)
    assert markers=={0,1}
    physical(sorted(markers))


if __name__=="__main__":
    import sys
    if "physical" in sys.argv:
        physical_inputs()
    elif "mixed" in sys.argv:
        test(8,4,[tuple(range(6)),(0,1,2,4,5,6)],[2,0])
    else:
        test(4,2,[(),(0,),tuple(range(4))],[9,0,0])
        test(6,3,[(),tuple(range(6))],[17,0])
        test(6,2,[(),tuple(range(6))],[20,3])
