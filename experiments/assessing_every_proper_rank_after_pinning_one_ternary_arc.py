"""Direct finite checks of the four-cell cost and the tight-rank argument."""
from collections import Counter
from itertools import product
from forcing_both_lines_and_branching_on_one_ternary_arc import SOURCE


def tiles():
    B=[SOURCE.index(i) for i in range(10)]
    table=Counter()
    costs={}
    for W in product(range(3),repeat=10):
        V=[(W[i],W[i+1],W[B[i]],W[B[i+1]]) for i in range(0,8,2)]
        if not all(not (a+b-c-d)%3 and (a==b or c==d) for a,b,c,d in V):
            continue
        x,y,z,t=(W[i] for i in (0,3,8,9))
        assert (x+y-z-t)%3==0
        table[x,y,z,t]+=1
        if x==t:
            continue
        r=x-t
        s,h=t*r%3,y*r%3
        a,b=sum(x!=y for x,y,_,_ in V),sum(z!=t for _,_,z,t in V)
        c=sum(sum(bool(p) for p in v)==3 for v in V)
        d=sum(sum(bool(p) for p in v)>=3 for v in V)
        assert c>=2+(s==1)-(h==1)
        assert (a,b)==((2,2),(1,2),(2,1))[(h-s)%3]
        bound=costs.setdefault((s,h), [5]*4)
        costs[s,h]=list(map(min,bound,(a,b,c,d)))
    assert len(table)==27
    for (x,y,z,t),v in table.items():
        assert v==((3 if t==y else 4) if x==t else (1 if t==y else 2))
    for j in range(4):
        row=[0,9999,9999]
        for k in range(1,2027):
            row=[min(row[i]+costs[i,p][j] for i in range(3)) for p in range(3)]
            assert row[0]==(k+(k%3!=0) if j<2 else 2*k)
    print("tile",len(table),sum(table.values()),sorted(Counter(table.values()).items()),costs)


def add(B, r):
    r=r.copy()
    while r:
        i=max(r)
        if i not in B:
            B[i]={k:a*r[i]%3 for k,a in r.items()}
            return True
        p=r[i]
        for j,w in B[i].items():
            r[j]=(r.get(j,0)-p*w)%3
            if not r[j]:
                del r[j]
    return False


def test(n, arcs):
    assert len(arcs)==2*n
    assert all(sum(((m>>u)^(m>>v))&1 for u,v in arcs)>=4
               for m in range(1,(1<<n)-1))
    # Switch signs to positive along a spanning tree.
    D={0}
    chords=set(range(2*n))
    while len(D)<n:
        k=next(k for k,(u,v) in enumerate(arcs) if (u in D)!=(v in D))
        D.update(arcs[k])
        chords.remove(k)
    stats=Counter()
    for neg in product((1,2), repeat=n+1):
        signs=dict(zip(sorted(chords),neg))
        B={}
        both=[]
        for u in range(n):
            incoming=[(i,signs.get(i,1)) for i,(_,v) in enumerate(arcs) if v==u]
            outgoing=[(i,1) for i,(v,_) in enumerate(arcs) if u==v]
            assert len(incoming)==len(outgoing)==2
            add(B,dict(incoming+[(j,2) for j,x in outgoing]))
            both.append([{i:a,j:3-b} for (i,a),(j,b) in (incoming,outgoing)])
        base=[add(B.copy(),{j:1}) for j in range(2*n)]
        for mask in range(1,(1<<n)-1):
            R=B.copy()
            for j,G in enumerate(both):
                if mask>>j&1:
                    for r in G:
                        add(R,r)
            gap=len(R)-len(B)-mask.bit_count()
            assert gap>=0
            if gap==0:
                stats['tight']+=1
                assert all(add(R.copy(),{j:1}) for j in range(2*n))
            for j in range(2*n):
                stats['pinned']+=1
                assert gap+int(add(R.copy(),{j:1}))>=int(base[j])
    print(n,len(set(frozenset(e) for e in arcs)),dict(stats))
    return stats


if __name__=='__main__':
    tiles()
    results=Counter()
    for n in range(2,7):
        for shifts in ((1,1),(1,2)) if n>=3 else ((1,1),):
            results+=test(n,[(j,(j+d)%n) for j,d in product(range(n),shifts)])
    assert results["tight"]>0
    print("total",dict(results))
