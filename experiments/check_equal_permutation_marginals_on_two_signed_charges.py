"""Two local charges suffice. Check every permutation on each signed projection."""
from collections import Counter
from itertools import combinations,permutations,product
from math import prod
from random import Random

from check_disagreement_of_adjacent_public_matching_charges import printed,holds
from join_matching_images_across_public_charge_cuts import Joined,paired
from two_public_matching_charges_at_each_three_shore_contact import Margins,restrict


def fixture(no):
    # First regular negative in the lexicographic test with a one-swap unique YES.
    t=[(0,0,0),(0,1,0),(0,2,1),(1,0,1),(1,1,1),
       (1,2,2),(2,0,2),(2,1,2),(2,2,0)]
    if not no:
        t[0],t[3]=(0,0,1),(1,0,0)
    return tuple(t)


def checked(t):
    n=len(t)//3
    for j in range(3):
        assert Counter(e[j] for e in t)=={i:3 for i in range(n)}
    return n


def generate(t,seed=1347):
    checked(t)
    blocks=[list(range(7+3*i,10+3*i)) for i in range(len(t))]
    rows=[]
    for j,q in enumerate((3,5,5)):
        for v in range(len(t)//3):
            sites=[s for e,b in zip(t,blocks) if e[j]==v for s in b]
            rows.append((q,sites+([-1,-6] if q==3 else [-1])))
    return printed(blocks,rows,lambda a,b:a==1 or a==0 and b==0,seed)


def ternary(t,seed=1347):
    n=checked(t)
    blocks=[list(range(7+3*i,10+3*i)) for i in range(n)]
    refs={}
    for x in range(n):
        for i,j in enumerate(k for k,e in enumerate(t) if e[0]==x):refs[j]=blocks[x][i]
    assert len(set(e[:2] for e in t))==len(t)
    rows=[]
    for v in range(n):
        rows.append((3,[refs[j] for j,e in enumerate(t) if e[2]==v]+[-1,-6]))
        rows.append((5,[-s for j,e in enumerate(t) if e[1]==v for s in blocks[e[0]] if s!=refs[j]]+[-1]))
    return printed(blocks,rows,lambda a,b:a==0,seed)


def matching_size(t):
    for j in range(len(t)//3,0,-1):
        for s in combinations(t,j):
            if all(len({e[p] for e in s})==j for p in range(3)):
                return j
    return 0


def census(model):
    profiles=[]
    sectors=[[],[]]
    for i,parts in enumerate(model.parts):
        assert sorted(map(len,parts.values()))==([2,4] if model.arity==2 else [2]*3)
    for keys in product(*model.parts):
        good=[]
        active=set(enumerate(keys))
        for p in (3,5):
            ok=all(len(active.intersection(row))==1 for row in model.slots[p])
            z=tuple(sum(key[k] for key in keys)%p for k,q in enumerate(model.m.orders)
                    if q==p)
            assert ok==(z==tuple(x for x,q in zip(model.target,model.m.orders) if q==p))
            good.append(ok)
            if ok:
                sectors[int(p==5)].append(keys)
        if all(good):
            profiles.append(keys)
    for words in sectors:
        for i,d in enumerate(model.parts):
            assert {w[i] for w in words}==set(d)
    diff=min(sum(u!=v for u,v in zip(a,b))
             for a in sectors[0] for b in sectors[1])
    return (*map(len,sectors),len(profiles),diff)


def inspect(model,planted,q):
    projection=restrict(model.m,q)
    blocks,names,leaves,raw=planted
    witnesses=list(model.witnesses(q))
    assert len(witnesses)==6
    common=[]
    for dest,word in witnesses:
        assert all(holds(r,word) for r in projection.raw)
        bits={i:word[abs(x)]^int(x<0) for i,x in enumerate(names) if i and abs(x) in word}
        common.append(bits)
        for i,block in enumerate(blocks):
            count=sum(bits[v] for v in block)
            assert count==(1+bits[leaves[i,0,0]] if model.arity==2 else 1)
    for i,block in enumerate(blocks):
        have=Counter()
        for bits in common:
            word=[]
            for token in range(3):
                index,=[j for j in range(3) if bits[leaves[i,token,j]]]
                word.append(index)
            have[tuple(word)]+=1
        assert have==Counter(permutations(range(3)))
    return common,len(projection.raw)


def run(arity,no,physical=False):
    t=fixture(no)
    n=checked(t)
    assert matching_size(t)==n-no
    clauses,planted=(generate if arity==2 else ternary)(t,1345+arity)
    model=Margins(clauses)
    m=model.m
    assert model.arity==arity and len(model.blocks)==(9 if arity==2 else 3)
    tally=census(model)
    P,length3=inspect(model,planted,3)
    Q,length5=inspect(model,planted,5)
    sites,names,leaves,raw=planted
    common={v for b in sites for v in b}|set(leaves.values())
    assert all(Counter(p[i] for p in P)==Counter(q[i] for q in Q) for i in common)
    if arity==2:
        assert tally==(27,6,int(not no),2*no)
        for p,q in product(P,Q):
            d=sum(p[leaves[i,0,0]]!=q[leaves[i,0,0]] for i in range(len(t)))
            assert d>=2*(n-matching_size(t))
            assert sum(p[i]!=q[i] for i in common)>=5*d
        assert prod(m.orders)==84375
    else:
        assert tally==(8+no,6,int(not no),no)
    j=Joined(clauses)
    j.build(Random(1347).getrandbits)
    assert j.coins==0
    w=j.join(model.bit)
    assert (w is None)==no
    if not no:
        assert len(w)==len(names)-1 and all(holds(c,w) for c in clauses)
        bits={i:w[abs(x)]^int(x<0) for i,x in enumerate(names) if i}
        assert all(holds(c,bits) for c in raw)
        selected=([i for i in range(9) if bits[leaves[i,0,0]]] if arity==2 else
                  [3*i+j for i,j in product(range(3),repeat=2) if bits[leaves[i,0,j]]])
        assert selected==[2,3,7]
    print("charges",arity,no,len(names)-1,len(clauses),length3,length5,
          "six calls each",tally,"order",prod(m.orders),"width",max(j.width),
          "marker",model.bit,flush=True)
    if physical and not no:
        from check_complete_ranked_public_words_from_shuffled_demand_clauses import lead
        signs=paired(clauses,Random(1347).getrandbits)
        for s,encoder in enumerate(signs):
            print("both leads",arity,s,encoder.labels,lead(encoder),flush=True)
    return model.bit


if __name__=="__main__":
    import sys
    if "physical" in sys.argv:
        from check_odd_prefixes_before_generating_a_public_pair import physical
        seen={run(r,False,physical=True) for r in (2,3)}
        assert seen=={0,1}
        physical(sorted(seen))
    else:
        for r in (2,3):
            for no in (True,False):
                run(r,no)
