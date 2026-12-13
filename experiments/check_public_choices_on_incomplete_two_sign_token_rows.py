"""Public group projections before a paired verification on signed token lists."""
from collections import Counter,defaultdict
from itertools import combinations, product
from random import Random
from math import comb
from a_first_public_pair_by_completing_an_unmarked_demand_sum import public
from normalized_cubic_slices_on_a_signed_three_sat_input import holds
from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from signed_token_destinations_with_separate_field_supports import Charges


def source(t,spares,switched,seed=1331,*,many=False,uniform=True):
    """Unmarked formula, followed by a private audit dictionary."""
    rng=Random(seed)
    n=30*t+spares
    sites=tuple(range(7,7+n))
    first=7+n
    header=[tuple(-(i+3) if b else i+3 for i,b in enumerate(r))
            for r in product(range(2),repeat=3) if any(r)]
    # Distinguished input, its copy forced zero, offset one.
    rows=header+[(-1,2,3),(1,-2,3),(-2,3,4),(6,3,4)]
    charts=[(3,[1,6]+list(sites[:6*t]+sites[30*t:])),(5,[1,6]+list(sites))]
    if many:
        charts=[(q,list(sites[i:i+2*q])+([] if i else [1,6]+list(sites[30*t:])))
                for q in (3,5) for i in range(0,30*t,2*q)]
    for q,s in charts:
        h=10
        while h*h//2<len(s):
            h+=2
        p=Demands(0,h,40+4*n.bit_length(),1,spread=len(s)-2)
        draws=[r for r,a in zip(p.rows,p.where,strict=True) if a and a[0]==q]
        names=dict(zip(p.source,s,strict=True))
        names[3]=3
        extra=sorted({abs(x) for r in draws for x in r}-names.keys())
        names.update((x,i) for i,x in enumerate(extra,first))
        first+=len(extra)
        rows.extend(tuple(names[abs(x)]*(1 if x>0 else -1) for x in r) for r in draws)
    leaves={}
    excludes=defaultdict(list)
    for i in range(30*t):
        v=list(range(first,first+4))
        prefix=list(range(first+4,first+6))
        first+=6
        a=v[0]
        for b,c in zip(v[1:-1],prefix):
            rows.extend(((a,b,-c),(-a,c,3),(-b,c,3),(-a,-b,3)))
            a=c
        rows.extend(((a,v[-1],3),(-a,-v[-1],3)))
        for b,x in enumerate(v):
            j=(2*(i//2)+b)%(30*t)
            bit=int(b>=2)^int(switched and i==j==0)
            leaves[i,j]=(x,bit)
            rows.append((-x,sites[j] if bit else -sites[j],3))
            excludes[j,None if uniform else bit].append(x)
    for pool in excludes.values():
        rows.extend((-a,-b,3) for a,b in combinations(pool,2))
    perm=list(range(1,first))
    rng.shuffle(perm)
    names=[0]+[rng.choice((-1,1))*i for i in perm]
    def shuffle(r):
        v=[names[abs(x)]*(1 if x>0 else -1) for x in r]
        rng.shuffle(v)
        return tuple(v)
    received=list(map(shuffle,rows))
    rng.shuffle(received)
    return tuple(received),(sites,names,leaves,rows)


def exact(spares,flip,t=1):
    # Classify by number z of forward assignments at every boundary.
    a=Counter()
    for z in range(3):
        f=(2*comb(2,z))**(15*t)
        for selected in (0,1):
            cnt=f*((2-z) if selected else 2+z)//4
            for w in range(spares+1):
                s=w+1+int(flip and selected)
                a[(s+3*t*z)%3,(s+15*t*z)%5]+=cnt*comb(spares,w)
    assert sum(a.values())==2**spares*(2*2**(15*t)+4**(15*t))
    return a

def check_word(t,spares,switched,a,info,word):
    sites,names,leaves,rows=info
    assert set(word)==set(map(abs,names[1:])) and all(holds(r,word) for r in a)
    raw={j:word[abs(x)]^int(x<0) for j,x in enumerate(names) if j}
    assert all(holds(r,raw) for r in rows)
    assert raw[1]==raw[2]==0 and raw[6]==1
    chosen=[(i,j) for (i,j),(x,b) in leaves.items() if raw[x]]
    assert len(chosen)==len({j for i,j in chosen})==len({i for i,j in chosen})==30*t
    assert all(raw[sites[j]]==leaves[i,j][1] for i,j in chosen)
    fwd=Counter(i//2 for i,j in chosen if i//2!=j//2)
    assert len({fwd[i] for i in range(15*t)})==1
    hit=int((0,0) in chosen)
    total=sum(raw[i] for i in sites[30*t:])
    assert switched*hit+total==14
    return fwd[0],hit,total


def run(t,spares,switched,*,many=False,uniform=True):
    from signed_token_destinations_with_separate_field_supports import at_two_shores,Fourier,produce
    from projecting_active_public_chains_before_materializing_the_monomials import parse
    rows,info=source(t,spares,switched,many=many,uniform=uniform)
    sites,names,leaves,raw=info
    sums=exact(spares,switched,t)
    assert public(rows) is None
    try:
        parse(rows)
    except ValueError:
        pass
    else:
        raise AssertionError("unmodified projection succeeded")
    m=Charges(rows)
    assert len(m.tokens)==30*t and len(m.sites)==30*t+spares
    assert m.marker==abs(names[1]) and m.offset==abs(names[6])
    assert m.initial==(3,)*(5*t if many else 1)+(5,)*(3*t if many else 1)
    assert m.orders==(3,5)
    assert all(len(row)==4 for row in m.options[:30*t])
    assert all(len(row)==2*spares for row in m.options[30*t:])
    assert all(len(row)==2*len(sites) for row in m.available[30*t:])
    left=at_two_shores(m.available,first=True)
    token,=[i for i,edges in enumerate(m.tokens)
             if abs(names[leaves[0,0][0]]) in [abs(x) for b,x in edges.values()]]
    first=sites.index(next(x for x in sites if abs(names[x])==m.sites[left[token]]))
    if t==1 and spares==13 and not many and uniform:
        assert first==1   # the changed edge to zero is missed
    mark,target=next(iter(m.targets.items()))
    assert len(m.targets)==1
    trial=Fourier(m,Random(1331).getrandbits)
    assert trial.coins==(4*30*t+2*spares**2)*trial.field.width
    selected=trial.choose(target)
    assert bool(selected)==bool(sums[0,0])
    raw_word=m.lift(mark,selected) if selected else None
    if uniform and not many:
        assert produce(rows,Random(1331).getrandbits)==raw_word
        # All weights one loses every coefficient to dummy permutations.
        assert Fourier(m,lambda n:1).choose(target) is None
    result=None
    if raw_word:
        result=check_word(t,spares,switched,rows,info,raw_word)
    else:
        assert len([v for v in sums.values() if v])==14
        assert all(sum(v for pair,v in sums.items() if not pair[k]) for k in range(2))
    print("acquired",t,spares,switched,many,uniform,len(names)-1,len(rows),
          "ranks",len(m.initial),len(m.orders),"bits",trial.coins,
          "ordinary site",first,"assignments before flow",sums[0,0],"draw",result,flush=True)


def signed_calls():
    from check_complete_ranked_public_words_from_shuffled_demand_clauses import lead,physical
    from signed_token_destinations_with_separate_field_supports import paired
    taps=set()
    for spares,switched in [(13,True),(14,False)]:
        rows,info=source(1,spares,switched)
        m=Charges(rows)
        signs=paired(rows,Random(1331).getrandbits)
        assert signs is not None
        for sign,enc in enumerate(signs):
            print("original",spares,sign,enc.labels,lead(enc),flush=True)
        taps.add(m.fixed[m.marker])
    assert taps=={0,1}
    physical(sorted(taps))


def rings():
    for d,f in [(13,False),(13,True),(14,False),(14,True)]:
        run(1,d,f)
    a=source(1,13,False)[0]
    b=source(1,13,True)[0]
    diff=[(i,j,x,y) for i,(p,q) in enumerate(zip(a,b,strict=True))
          for j,(x,y) in enumerate(zip(p,q)) if x!=y]
    assert len(diff)==1 and diff[0][2]==-diff[0][3]
    print("one literal",diff,flush=True)
    for f in (False,True):
        run(1,13,f,uniform=False)

def algebra():
    """Independent exact permutations for rank, determinant and parallel choices."""
    from itertools import permutations
    from types import SimpleNamespace
    from signed_token_destinations_with_separate_field_supports import (
        at_two_shores,reduce_tags,Fourier)
    from projecting_active_public_chains_before_materializing_the_monomials import group_det
    from rainbow_matchings_in_the_compact_sat_source import projection
    rng=Random(421337)
    counts=Counter()
    for n in range(1,7):
        for rep in range(20):
            opts=tuple(tuple((j,x) for j in range(n) for x in range(2)
                       if (j==i and not x) or rng.randrange(5)==0)
                       for i in range(n))
            kept=at_two_shores(opts)
            triples=[(i,j,x) for i,t in enumerate(opts) for j,x in t]
            _,allowed=projection(triples,set(range(len(triples))),0,1)
            assert {triples[e] for e in allowed}=={(i,j,x)
                    for i,t in enumerate(kept) for j,x in t}
            orders=(3,5)
            tags=tuple(tuple(tuple(rng.randrange(q) for q in orders)
                       for _ in row) for row in kept)
            family=defaultdict(list)
            for cols in permutations(range(n)):
                for a in product(*([k for k,(j,b) in enumerate(t) if j==cols[i]]
                                    for i,t in enumerate(kept))):
                    tag=tuple(sum(tags[i][k][s] for i,k in enumerate(a))%q
                              for s,q in enumerate(orders))
                    family[tag].append(a)
            matrix=[[set() for j in range(n)] for i in range(n)]
            for i,t in enumerate(kept):
                for k,(j,b) in enumerate(t):
                    matrix[i][j]^={tags[i][k]}
            odd=group_det(matrix,orders)
            assert odd=={x for x,A in family.items() if len(A)%2}
            targets=dict(enumerate(product(range(3),range(5))))
            m=SimpleNamespace(options=kept,tags=tags,orders=orders,sites=range(n),targets=targets)
            reduce_tags(m)
            for b,t in targets.items():
                for x,words in family.items():
                    for a in words:
                        v=tuple(sum(m.tags[i][k][s] for i,k in enumerate(a))%q
                                for s,q in enumerate(m.orders))
                        assert (m.targets.get(b)==v)==(x==t)
                        counts["comparisons"]+=1
            trial=Fourier(m,rng.getrandbits)
            for b,tag in m.targets.items():
                goal=targets[b]
                z=0
                words=family[goal]
                for w in words:
                    x=1
                    for i,k in enumerate(w):
                        x=trial.field.mul(x,trial.weights[i][k])
                    z^=x
                chosen=trial.choose(tag)
                assert (chosen is not None)==bool(z)
                if chosen is not None:
                    assert chosen in words
                counts["ok" if z else "cancelled" if words else "empty"]+=1
            counts["matrices"]+=1
    try:
        at_two_shores((((0,0),),((0,1),)))
    except ValueError:
        pass
    else:
        raise AssertionError("missing right site accepted")
    print("exact",dict(counts),flush=True)


if __name__=="__main__":
    import sys
    if "physical" in sys.argv:
        signed_calls()
    elif "many" in sys.argv:
        for t in (1,2):
            for f in (False,True):
                run(t,13,f,many=True)
    elif "rings" in sys.argv:
        rings()
    else:
        algebra()
