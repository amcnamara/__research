from itertools import combinations, product
from collections import Counter, deque
from time import perf_counter

def subspaces(n,r):
    for piv in combinations(range(n),r):
        slots=[(i,j) for i,p in enumerate(piv) for j in range(p+1,n) if j not in piv]
        initial=tuple(1<<j for j in piv)
        todo=[initial]
        for i,j in slots:
            todo.extend([row[:i]+(row[i]|1<<j,)+row[i+1:] for row in todo])
        for row in todo:yield row,piv

def combo(rows):
    ans=[0]
    for row in rows:ans.extend([z^row for z in ans])
    return ans

def span(rows):
    s={0}
    for row in rows:s.update({z^row for z in s})
    return s

def candidate(m,C):
    d=m-1;nrm=[sum(((c>>j)&1)<<i for i,c in enumerate(C)) for j in range(2*m)]
    for sw in product((0,1),repeat=d):
        ba=[nrm[2*i+t] for i,t in enumerate(sw)]
        vals=combo(ba)
        if len(set(vals))==1<<d:break
    else:raise AssertionError
    coeff={v:i for i,v in enumerate(vals)}
    A=[coeff[nrm[2*i+1-t]] for i,t in enumerate(sw)]
    ma=coeff[nrm[-1]]|coeff[nrm[-2]]
    paths={i:1<<i for i in range(d) if ma>>i&1};q=deque(paths)
    while q:
        i=q.popleft()
        for j in range(d):
            if A[i]>>j&1 and j not in paths:
                paths[j]=paths[i]|1<<j;q.append(j)
    assert len(paths)==d
    result=0
    for i,t in enumerate(sw):
        c=1^((A[i]&paths[i]).bit_count()%2)
        result|=1<<(2*i+t)
        result|=(1^c)<<(2*i+1-t)
    return result

def run(m):
    r=m-1; ee=1<<(2*m)
    masks=[(s,sum(3<<(2*i) for i in range(m) if s>>i&1)) for s in range(1,(1<<m)-1)]
    fs=[z for z in range(ee) if all(z>>(2*i)&3 for i in range(m))]
    evenbits=sum(1<<(2*i) for i in range(m))
    wt=lambda z: ((z|(z>>1))&evenbits).bit_count()%2
    dual=lambda z: ((z&evenbits)<<1)|((z>>1)&evenbits)
    counts=Counter()
    for g,piv in subspaces(2*m,r):
        C=combo(g)
        if any(len({z&mask for z in C})<1<<s.bit_count() for s,mask in masks):continue
        counts['minimal']+=1
        basis={1<<p:x for p,x in zip(piv,g)}
        red=lambda z: z^C[sum(((z>>p)&1)<<i for i,p in enumerate(piv))]
        pm=sum(1<<p for p in piv)
        quotient=[z for z in range(ee) if not z&pm]
        good={red(z) for z in fs}
        bad=set(quotient)-good
        assert len(bad)<=1
        cand=red(candidate(m,g))
        assert not bad or bad=={cand}
        iso=all(not ((dual(x)&y).bit_count()%2) for i,x in enumerate(g) for y in g[:i])
        counts['isotropic']+=iso
        counts['fail']+=bool(bad)
        if iso:
            four=[z for z in quotient if all((dual(z)&u).bit_count()%2==wt(u) for u in g)]
            assert len(four)==4
            assert {z for z in four if wt(z)!=m%2}==bad
    print(m, dict(counts),flush=True)
for m in range(1,5):
    run(m)
