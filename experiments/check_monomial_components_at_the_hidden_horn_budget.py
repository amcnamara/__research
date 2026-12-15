"""Verify both children of the charged split independently on small inputs."""
from collections import Counter
from itertools import combinations,product
from random import Random
from hashlib import sha256
from struct import pack

from check_horn_deletions_that_change_under_identical_mixed_rows import (
    close,groups,minimum,masks,hidden,
)
from dependent_parity_squares_around_one_clause import pair,raw,safe
from check_binary_phases_and_shared_passive_inputs import closure
from compatible_selector_arms_on_hidden_cubic_maps import Omission
from reading_triangle_components_before_a_physical_pin import emit,observe,value
from paying_for_one_hidden_site_on_a_long_forced_parity_path import Reader,public


def path(m,yes,offset=2):
    assert m>=5
    d,e,f = [1<<(offset+j) for j in range(3)]
    base = offset+3
    x = [1<<(base+j) for j in range(m)]
    middle = m//2
    B = d|e|f|x[middle]
    H = []
    for j in range(m-1):
        H.extend(pair([d,e][j%2],0,x[j],x[j+1],0))
    y = [1<<(base+m+j) for j in range(m)]
    for j in range(m):
        H.extend(pair(f,1,x[j],y[j],0))
    for j,v in enumerate([x[0],x[-1]]+y):
        H.extend(pair(v,int(j==0 or 2<=j<middle+2),d,1<<(base+2*m+j),0))
    n = base+3*m+2
    for j in range(8):
        u,v = 1<<n,2<<n
        H.extend(pair(d,j&1,u,v,0))
        H.extend(pair(e,(j>>1)&1,v,d,0))
        H.extend(pair(f,(j>>2)&1,u,d,int(not (yes and j==0))))
        n+=2
    z = sum(x[middle+1:])+sum(y[middle:])
    assert all((s&~B&~(v^z)).bit_count()<=1 for s,v in H)
    return n,H,B,d,e,f,x


def measured():
    for m in [5,9,25,101]:
        for yes in (False,True):
            n,H,B,d,e,f,x = path(m,yes)
            assert closure(n,H)[0]==set(H)
            job = Reader(n,H)
            assert all((c&B).bit_count()<=1 for c in job.parts)
            P = job.owner[d]|job.owner[e]|job.owner[f]
            root = job.step(P,d|e|f,0)
            if yes:
                assert root.path==sum(x) and x[m//2] not in root.choices
                for b in [0,1]:
                    child = job.step(P|job.owner[x[0]],root.fixed|x[0],root.value|b*x[0])
                    assert child.fixed&sum(x)==sum(x)
            else:
                assert root.answer=="NO"
            log,prior = {},{}
            verdict,w = job.trial(4,log)
            prev,_ = safe.decide(n,H,4,prior,cap=8)
            assert verdict==("YES" if yes else "NO")
            print("path",m,yes,job.d,len(root.choices),
                  log,prev,prior["ranks"])

def mixed():
    for good in [False,True]:
        n,H,B,*_ = path(5,good)
        N,rows,labels,_ = emit(n,H,2,3408)
        digest = sha256()
        for row in rows:
            digest.update(pack("<I"+"Q"*len(row),len(row),*row))
        obs = observe(N,rows)
        G = closure(n,obs.H)[0]
        log = {}
        job = Reader(len(obs.variables),G)
        verdict,w = job.trial(4,log)
        assert job.d==9 and verdict==("YES" if good else "NO")
        x = None
        if good:
            x = obs.lift(w)
            assert not any(value(N,x,row) for row in rows)
            before = sum(x[j]<<i for i,j in enumerate(labels))
            assert all(before&m!=v for m,v in H)
        alt = Omission(n,G)
        compare = {}
        old,y = alt.complete(alt.best(),3,compare)
        assert old==verdict and len(compare["both"])==3
        print("physical",N,len(rows),digest.hexdigest(),log,old,compare["cases"],
              sha256(x[1:]).hexdigest() if x else "-")



def prime():
    for t in [2,3,7]:
        n = 4*t+1
        F,G,H = ([row for block in groups(t) for j,row in enumerate(block) if j!=o]
                 for o in (0,2,-1))
        assert closure(n,F)==closure(n,G)==closure(n,H)
        job = Reader(n,H)
        assert job.d==3 and job.trial(1)[0]=="YES"
        counts = probe(n,H,1<<(n-1))
        assert sum(counts.values())==6*t and counts[1,1]==2*t and counts[3,3]==4*t
        print("local tables",t,counts)
        if t==2:
            assert [minimum(n,X)[0] for X in [F,G,H]]==[1,2,2]
            N,rows,_ = hidden(n,masks(n,F),9171)
            log = []
            ans,w = public(N,rows,1,3,log)
            assert ans=="YES" and not raw.values(rows,raw.point(N,w))
            print("same print",N,len(rows),w.bit_count(),log)


def audit(job,B,z,totals):
    # Independence from the exposed branch policy. Visit every candidate
    # with the promised payment, testing both values including contradictions.
    from paying_for_one_hidden_site_on_a_long_forced_parity_path import up
    for h,rows in job.gates.items():
        if not any((i& B) and ((u|v)&B) for i,b,u,v,e in rows):
            assert all((i&B or bool(i&z)!=b) for i,b,u,v,e in rows)
    mixed = sum(i for i,arms in raw.links(job.n,job.H).items() if all(arms))
    k = B.bit_count()
    assert mixed.bit_count() <= k+(job.d+1)*k*(k-1)//2
    def visit(P,fixed,value):
        s = job.step(P,fixed,value)
        totals[s.reason or s.answer] += 1
        assert s.answer!="OPEN"
        if s.answer in ("YES","NO"):
            return
        assert len(s.choices)<=2*(job.d+1)+1
        good = [i for i in s.choices if B&i or (i&s.path and B&s.path)]
        assert good
        for i in good:
            c = job.owner[i]
            assert (c&B).bit_count()==1
            for b in [0,1]:
                PP = P|c
                r = up([(m,a) for m,a in job.H if not m&~PP],s.fixed|i,s.value|i*b)
                if r is None:
                    totals["paid contradiction"] += 1
                else:
                    assert not B&PP&~r[0]
                    visit(PP,*r)
    visit(0,0,0)


def generated(seed=223667):
    rng = Random(seed)
    totals = Counter()
    for n in range(4,11):
        for _ in range(360):
            k = rng.randrange(1,min(n-1,5))
            wild = rng.sample(range(n),k)
            B = sum(1<<i for i in wild)
            label = [rng.randrange(k+1) for j in range(n)]
            for j,i in enumerate(wild):
                label[i] = j
            z = rng.getrandbits(n)
            selected = {}
            options = []
            for i in range(n):
                for j,h in combinations(range(n),2):
                    if i in (j,h) or label[j]!=label[h]:
                        continue
                    for b,e in product(range(2),repeat=2):
                        G = pair(1<<i,b,1<<j,1<<h,e)
                        A = [(m,v) for m,v in G if (m&~B&~(z^v)).bit_count()<=1]
                        if A:
                            options.append((G,A))
            rng.shuffle(options)
            Q = raw.Span([])
            F = []
            heads = []
            for full in [True,False]:
                for G,A in options:
                    scope = G[0][0]
                    if scope in selected or (len(A)==2)!=full:
                        continue
                    i,arms = next(iter(raw.links(n,G).items()))
                    b = int(bool(arms[1]))
                    row = raw.multiply(n,2*i+1-b,arms[b][0])
                    if full:
                        if rng.random()>.52:
                            continue
                        top = row>>(n+1)
                        if not raw.Span(heads).residue(top) and Q.residue(row):
                            continue
                        heads.append(top)
                        Q = raw.Span(Q.basis+[row])
                    elif Q.residue(row):
                        continue
                    selected[scope] = G
                    F.extend(A)
            H = [row for G in selected.values() for row in G]
            if closure(n,F)[0]!=set(H):
                continue
            rng.shuffle(H)
            job = Reader(n,H)
            assert all((c&B).bit_count()<=1 for c in job.parts)
            audit(job,B,z,totals)
            ans,w = job.trial(k)
            sat = {x for x in range(1<<n) if all(x&m!=v for m,v in F)}
            assert (ans=="YES" and w in sat) if sat else (ans=="NO")
            totals["instances"] += 1
            totals["unforced corners"] += len(H)-len(F)
            totals["full "+ans] += 1
    print("true-deletion checks",totals)


def two_deletions():
    for r in [3,8,32]:
        n=3*r+2
        H=[]
        for j in range(r):
            i=4<<(j*3)
            H.extend(pair(i,0,1,2,0)+pair(i,1,2*i,4*i,0))
        assert all(v and (s&~3&~v).bit_count()<=1 for s,v in H)
        assert closure(n,H)[0]==set(H)
        job = Reader(n,H)
        assert job.d==2 and 3 in job.parts and job.trial(2)[0]=="OPEN"
        assert all((c&3)==0 for c in job.step().choices)
        print("same two deleted endpoints",r,"OPEN, actual zero works")


def assignments(m):
    x=m
    while True:
        yield x
        if not x:break
        x=(x-1)&m

def probe(n,H,B):
    hist=Counter()
    for group in Reader(n,H).gates.values():
        group=[(i,b,u|v,e) for i,b,u,v,e in group]
        C=0
        for i,t,e,f in group:C|=i|e
        S=[w for w in assignments(C) if all(bool(w&i)!=t or (w&e).bit_count()%2==f for i,t,e,f in group)]
        assert S
        unp=C&~B
        for v in assignments(C&B):
            T={w&unp for w in S if w&B==v}
            if not T:continue
            assert all(x&y in T for x in T for y in T)
            for i,t,e,f in group:
                m=e|i
                if m&B:continue
                for a in assignments(m):
                    if bool(i&a)!=t or (e&a).bit_count()%2==f:continue
                    if all(any(not (x^a)&(m^(1<<j)) for x in T) for j in raw.bits(m)):
                        hist[len(group),t]+=1
                    else:
                        hist[len(group),2+t]+=1
    return hist

if __name__=="__main__":
    prime()
    generated()
    two_deletions()
    measured()
    mixed()
