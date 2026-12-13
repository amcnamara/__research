"""A chain of complete token choices exchanging ternary and quinary demands."""
from collections import Counter,defaultdict
from itertools import combinations, permutations, product
from math import prod
from random import Random
from signed_token_destinations_with_separate_field_supports import Charges
from shared_demand_sites_in_two_cubic_charge_graphs import Demands,holds


def chain(m,no,*,k=3,seed=1338):
    assert m>=2 and m%2==0 and k>=3 and k%15==3
    sites=[list(range(7+j*k,7+(j+1)*k)) for j in range(m)]
    charts=[(3,sites[0]+[-1,6]),(3,sites[-1]+[-1,-6 if no else 6])]
    for i in range(m-1):
        q=3 if i%2 else 5
        s=sites[i]+[-x for x in sites[i+1]]
        charts.append((q,s+([-1,-6] if q==5 else [])))
    return printed(sites,charts,lambda token,j:token==1 or token==0 and j==0,seed)


def proper(n,formula,seed=1338):
    """One local block whose quinary image contains the encoded SAT target."""
    assert n and formula and all(len(set(map(abs,r)))==len(r)==3 and
                                all(0<abs(v)<=n for v in r) for r in formula)
    k=3*((n+2*len(formula)+2)//3)
    sites=[list(range(7,7+2*k))]
    charts=[(3,sites[0])]
    for i,clause in enumerate(formula):
        r=[sites[0][abs(x)-1]*(1 if x>0 else -1) for x in clause]
        charts.append((5,r+sites[0][n+2*i:n+2*i+2]+[-1,-6]))
    return printed(sites,charts,lambda token,j:token<k,seed)


def printed(sites,charts,rule,seed,*,side=10):
    assert side>=4 and side%2==0
    rng=Random(seed)
    m,k=len(sites),len(sites[0])
    first=7+m*k
    header=[tuple(-(i+3) if b else i+3 for i,b in enumerate(r))
            for r in product(range(2),repeat=3) if any(r)]
    rows=header+[(-1,2,3),(1,-2,3),(-2,3,4),(-6,3,4)]
    for q,s in charts:
        h=side
        while h*h//2<len(s):
            h+=2
        p=Demands(0,h,40+4*(m*k).bit_length(),1,spread=len(s)-2)
        draws=[r for r,a in zip(p.rows,p.where,strict=True) if a and a[0]==q]
        names=dict(zip(p.source,s,strict=True))
        names[3]=3
        extra=sorted({abs(x) for r in draws for x in r}-names.keys())
        names.update((x,i) for i,x in enumerate(extra,first))
        first+=len(extra)
        rows.extend(tuple(names[abs(x)]*(1 if x>0 else -1) for x in r) for r in draws)
    leaves={}
    for si,block in enumerate(sites):
        conflicts=defaultdict(list)
        for token in range(k):
            v=list(range(first,first+k))
            prefix=list(range(first+k,first+2*k-2))
            first+=2*k-2
            a=v[0]
            for b,c in zip(v[1:-1],prefix,strict=True):
                rows.extend(((a,b,-c),(-a,c,3),(-b,c,3),(-a,-b,3)))
                a=c
            rows.extend(((a,v[-1],3),(-a,-v[-1],3)))
            for j,(x,s) in enumerate(zip(v,block,strict=True)):
                bit=rule(token,j)
                rows.append((-x,s if bit else -s,3))
                leaves[si,token,j]=x
                conflicts[s].append(x)
        for pool in conflicts.values():
            rows.extend((-a,-b,3) for a,b in combinations(pool,2))
    perm=list(range(1,first))
    rng.shuffle(perm)
    names=[0]+[rng.choice((-1,1))*x for x in perm]
    def shuffle(r):
        v=[names[abs(x)]*(1 if x>0 else -1) for x in r]
        rng.shuffle(v)
        return tuple(v)
    clauses=list(map(shuffle,rows))
    rng.shuffle(clauses)
    return tuple(clauses),(sites,names,leaves,rows)

def hard():
    import networkx as nx
    from join_matching_images_across_public_charge_cuts import Joined
    from signed_token_destinations_with_separate_field_supports import Charges
    for no in (False,True):
        f=list(product((1,-1),(2,-2),(3,-3)))
        if not no:
            f[-1]=(1,-2,-3)
        solutions=[x for x in product(range(2),repeat=3)
                   if all(holds(r,dict(enumerate(x,1))) for r in f)]
        assert solutions==([] if no else [(1,1,1)])
        rows,(blocks,names,leaves,raw)=proper(3,f)
        m=Charges(rows,defer_cap=True)
        assert m.orders==(5,)*8 and 5**8>len(rows)
        assert len(m.tokens)==42 and all(len(z)==42 for z in m.options)
        g=nx.Graph((i,~j) for i,opts in enumerate(m.options) for j,b in opts)
        assert nx.is_connected(g)
        try:
            Joined(rows)
        except ValueError:
            pass
        else:
            raise AssertionError("local cap should be exceeded")
        checked=0
        for x in product(range(2),repeat=3):
            for r in f:
                count=sum(x[abs(y)-1]==int(y>0) for y in r)
                assert bool(count)==any((count+u+v+2)%5==0
                                        for u,v in product(range(2),repeat=2))
                checked+=1
        # Restore the occurrence matching of the one known true word
        # independently of the cap refusal above.
        if solutions:
            x=list(solutions[0])
            for r in f:
                missing=3-sum(y>0 for y in r)
                x.extend([1]*missing+[0]*(2-missing))
            x.extend([0]*(21-len(x)))
            x.extend([1]*(21-sum(x))+[0]*sum(x))
            dest=[i for bit in (1,0) for i,b in enumerate(x) if bit==b]
            active={abs(names[leaves[0,i,j]]) for i,j in enumerate(dest)}
            choice=[]
            for a,t in enumerate(m.tokens):
                j,=[j for j,(_,l) in t.items() if abs(l) in active]
                choice.append(m.options[a].index((j,t[j][0])))
            word=m.lift(m.fixed[m.marker],choice)
            assert all(holds(r,word) for r in rows)
        print("proper",no,len(names)-1,len(rows),checked,len(solutions),
              len(m.orders),prod(m.orders),flush=True)

def actual(m,k,no,*,physical=False):
    from check_complete_ranked_public_words_from_shuffled_demand_clauses import lead
    from join_matching_images_across_public_charge_cuts import (
        Joined,add,paired,acquire,
    )
    rows,(blocks,names,leaves,raw)=chain(m,no,k=k)
    j=Joined(rows)
    s=j.m
    assert s.orders==(3,)*(m//2+1)+(5,)*(m//2)
    assert len(j.blocks)==m and all(p.span.size==15 for p in j.blocks)
    assert j.width==[1]+[5 if i%2==0 else 3 for i in range(m-1)]+[1]
    witness=s.fixed[s.marker]
    target=add(s.targets[witness],j.base,s.orders,-1)
    assert not any(j.suffix[0].reduce(target))
    assert prod(s.orders)==j.suffix[0].size
    if prod(s.orders)>len(rows):
        try:
            Charges(rows)
        except ValueError:
            pass
        else:
            raise AssertionError("global table unexpectedly admitted")
    j.build(Random(1338).getrandbits)
    assert all(len(im)==2 for im in j.images)
    answer=j.join(witness)
    check_answer(answer,rows,blocks,names,leaves,raw,no)
    if k==3:
        for p,image in zip(j.blocks,j.images):
            weights=Counter()
            for permutation in permutations(range(3)):
                choice=tuple(next(u for u,(v,b) in enumerate(row) if v==col)
                             for row,col in zip(p.opts,permutation))
                weights[p.total(choice)]+=1
            assert set(weights)==set(image) and sorted(weights.values())==[2,4]
        all_choices=Counter()
        for labels in product(*j.images):
            y=j.zero
            for local in labels:
                y=add(y,local,s.orders)
            all_choices[y]+=1
        counts=[sum(v for x,v in all_choices.items()
                    if all(a==b for a,b,p in zip(x,target,s.orders) if p==q))
                for q in (3,5)]
        assert counts==[2**(m//2-1),2**(m//2)]
        assert all_choices[target]==1-no
        old=[set(im) for im in j.images]
        j.build(Random(1339).getrandbits,force_random=True)
        assert old==[set(im) for im in j.images]
        check_answer(j.join(witness),rows,blocks,names,leaves,raw,no)
    else:
        counts=[]
        assert j.coins==m*k*k*8*(30*m-1).bit_length()
    # The coordinate names and row sparsity are unnecessary for the order.
    # Apply independent reversible row additions at the two primes.
    rng=Random(43)
    before=[p.left for p in j.blocks]
    def mix(row):
        vals=list(row)
        for a,b in sweeps:
            vals[a]=(vals[a]+vals[b])%s.orders[a]
        return tuple(vals)
    sweeps=[tuple(rng.sample([i for i,q in enumerate(s.orders) if q==p],2))
            for _ in range(8*m) for p in (3,5)]
    s.tags=tuple(tuple(mix(x) for x in r) for r in s.tags)
    assert before==[p.left for p in acquire(s)]
    print("received",m,k,no,len(names)-1,len(rows),"global",prod(s.orders),
          "components",len(j.blocks),"overlap",j.width,"counts",counts,
          "random comparison bits",j.coins,"marker",witness,flush=True)
    if physical and not no:
        full=paired(rows,Random(1338).getrandbits)
        assert full
        for sign,encoder in enumerate(full):
            print("both signed rows",m,k,sign,encoder.labels,lead(encoder),flush=True)
    return witness


def check_answer(out,rows,sites,names,leaves,raw,no):
    assert no==(out is None)
    if no:
        return
    assert len(out)==len(names)-1 and all(holds(r,out) for r in rows)
    bits={i:out[abs(x)]^int(x<0) for i,x in enumerate(names) if i}
    assert all(holds(r,bits) for r in raw)
    assert all(sum(bits[x] for x in block)==2 for block in sites)
    assert all(bits[leaves[i,0,0]] for i in range(len(sites)))


if __name__=="__main__":
    import sys
    from check_complete_ranked_public_words_from_shuffled_demand_clauses import physical
    if "hard" in sys.argv:
        hard()
    elif "physical" in sys.argv:
        markers={actual(m,k,False,physical=True)
                 for m,k in ((10,3),(4,18),(4,3))}
        assert markers=={0,1}
        physical(sorted(markers))
    else:
        for m,k in ((4,3),(10,3),(4,18)):
            for no in (False,True):
                actual(m,k,no)
