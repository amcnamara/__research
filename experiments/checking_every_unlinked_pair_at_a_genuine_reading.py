"""Exhaust small projections and test simultaneous coverage of all wire pairs."""
from collections import Counter,defaultdict
from itertools import combinations,product
from random import Random

from prescribing_any_unlinked_pair_on_a_genuine_address import (
    Print,indices,preview,rows,parameters,prefix,signed_score,bit,valid,value,
)
from check_odd_syndrome_isolation_on_translated_cycles import (
    cycle,candidate,physical_pair,
)
from testing_the_active_choice_against_a_hidden_pigeon_collision import base,graph


def pairs(n,m,G):
    names=tuple(G.id)
    assert set(names)<=set(preview(n,m))
    edges={tuple(sorted((abs(i),abs(j)))) for row in G.clauses
           for i,j in combinations(row,2)}
    skipped=0
    for I in combinations(names,2):
        p=G.pivot(I)
        if p is None:
            skipped+=1
            assert tuple(sorted(G.id[s] for s in I)) in edges
        else:
            assert all((not prefix(s)) or s[1]!=p for s in I)
            assert sum(G.form[s][0]>>p&1 for s in I)==1
    assert skipped==21*m
    return len(names)*(len(names)-1)//2-skipped


def short():
    n=3
    F=((1,-2,-3),)
    rng=Random(175)
    total=trials=0
    for u in range(16):
        R=tuple(u for _ in range(parameters(n,1)[2]))
        G=Print(n,F,R)
        for x in range(8):
            assert valid(G.clauses,G.word(x))==valid(F,x)
        total+=pairs(n,1,G)
        tests=[(0,),(("pad",0),("end",0))]
        if u>1:
            tests.append((("pad",0),("part",0,1)))
            tests.append((("part",0,1),("end",0)))
        if u>>1 in (3,5,6,7):
            tests.append((("part",0,2),("part",0,4)))
        for _ in range(4):
            I=tuple(rng.sample(list(G.id),2))
            if G.pivot(I) is not None:
                tests.append(I)
        for I in tests:
            p=G.pivot(I)
            lifts=[]
            for q in range(16):
                M=G.impose(I,q)
                T=Print(n,F,M)
                assert T.pivot(I)==p
                assert all(T.form[s]==G.form[s] for s in I)
                a=0
                for s in I:
                    a^=T.effective(s)
                assert a==q
                lifts.append(M[p])
                trials+=1
            assert sorted(lifts)==list(range(16))
    print("tested qualifying mask pairs and prescribed rows",total,trials)


def two_genuine_rows():
    F=cycle(4,43)
    Random(9820).shuffle(F)
    n=8
    rng=Random(4)
    slots=(("part",0,1),("part",1,1))
    R=rows(n,len(F),rng)
    def chooser(G):
        # Uses the solver from the earlier control. The unknown bit is never
        # supplied to this routine, nor is the proposed address.
        x=candidate(G.n,G.F)
        w=G.word(x)
        assert valid(G.clauses,w)
        i,j=sorted(G.id[s] for s in slots)
        # The declaration avoids the genuine pattern.
        return i,j,1-bit(w,i),bit(w,j)
    for first in (6,12):
        z=physical_pair(first,False)&1
        assert value(first,candidate(n,F))==z
        results=[]
        for kind in (1,2,3):
            A=[signed_score(n,F,R,slots,kind,first,b,chooser) for b in range(2)]
            assert A[0]==-A[1]
            results.append(A[z])
        assert results==[-1,1,-1]
        print("first actual bit, three actual scores, matched mean",z,results,0)


def blocker(W):
    # One released collision. No other clause uses two distinct fillers.
    C,missing=base(graph(3))
    e=12
    a=e+1
    old=[row+(a,) if row==missing else row for row in C]
    old.extend((-a,i if i%3==1 else -i) for i in range(1,e+1))
    old.extend((-a,-i) for i in range(a+1,a+W+1))
    F=[]
    for row in old:
        if len(row)==3:
            F.append(row)
        else:
            pad=next(i for i in (1,2,3) if i not in map(abs,row))
            F.extend([row+(pad,),row+(-pad,)])
    x=sum(1<<j for j in range(0,e,3))
    assert valid(F,x|(1<<e))
    assert sum(not valid([row],x) for row in F)==1
    return tuple(F),a,x


def distance(G,start,W):
    # Disjoint thirds: distance at most two would mean agreement on one whole third.
    assert W%3==0
    chunks=[defaultdict(list) for _ in range(3)]
    seen=Counter()
    X=(1<<(W//3))-1
    for s,(mask,_,_) in G.form.items():
        seen[mask]+=1
        if seen[mask]>1:
            continue
        v=G.effective(s)>>(start+1)
        assert v.bit_count()>=3
        for j,table in enumerate(chunks):
            key=v>>(j*W//3)&X
            assert all((a^v).bit_count()>=3 for a in table[key])
            table[key].append(v)
    assert Counter(seen.values())=={1:G.N-7*len(G.F),7:len(G.F)}
    return len(seen)


def simultaneous():
    W=60
    F,a,x=blocker(W)
    n=W+a
    rng=Random(1878)
    G=Print(n,F,rows(n,len(F),rng))
    count=distance(G,a,W)
    assert valid(G.clauses,G.word(x|(1<<(a-1))))
    # Test actual pair prescriptions with the sole old collision still present.
    special=[s for s in G.id if G.form[s][2] and any(abs(t)>a for t in G.form[s][2])]
    tested=0
    for s,t in (rng.sample(special,2) for _ in range(12)):
        if G.pivot((s,t)) is None:
            continue
        i,j=G.id[s],G.id[t]
        remove={abs(k)-1 for r in (s,t) for k in G.form[r][2]}
        D={}
        for l in range(a,n):
            if l in remove:
                continue
            v=tuple((G.effective(r)>>(l+1))&1 for r in (s,t))
            if any(v):
                D[v]=l
        assert len(D)>=2
        b,c=list(D.values())[:2]
        assert len({tuple(value(G.effective(r),x^(B<<b)^(C<<c)) for r in (s,t))
                    for B,C in product(range(2),repeat=2)})==4
        if not tested:
            seen=set()
            for B,C in product(range(2),repeat=2):
                y=x^(B<<b)^(C<<c)
                w=G.word(y)
                seen.add((bit(w,i),bit(w,j)))
                assert sum(not valid([row],y) for row in F)==1
                # Failed NAE checks in the gadget of the original collision only.
                assert sum(not valid([row],w) for row in G.clauses)==6
            assert len(seen)==4
        tested+=1
    assert tested
    print("one released block",n,len(F),G.N,len(G.clauses),count,
          "projected rows, charged pairs",tested)


if __name__=='__main__':
    short()
    two_genuine_rows()
    simultaneous()
