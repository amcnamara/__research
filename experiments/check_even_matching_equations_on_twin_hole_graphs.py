"""The even doubled graph, tested on literal sum-of-indicators axioms over F2.

Monomials are sorted tuples, including repeated factors. No multilinearization
is used to discharge an equation or to estimate its derivation degree.
"""
from itertools import combinations, product
from random import Random


def graph(n, seed):
    """Union of four permutations, then remove the last hole."""
    rng = Random(seed)
    p = [rng.sample(range(n),n) for _ in range(4)]
    return sorted({(i,j) for a in p for i,j in enumerate(a) if j<n-1})


def doubled(n,E):
    """Even vertices 0..2(2n-1)-1. Record the affine map for every edge."""
    size = 2*n-1
    sides = [{(i,)} for i in range(len(E))]
    vertices = 2*size
    edges = []
    maps = []
    for shift in (0,size):
        edges.extend((shift+i,shift+n+j) for i,j in E)
        maps.extend(sides)
    for j in range(n-1):
        edges.append((n+j,size+n+j))
        maps.append({()} | {(i,) for i,e in enumerate(E) if e[1]==j})
    assert len(edges)==len(set(edges)) and all(0<=u<v<vertices for u,v in edges)
    return vertices,edges,maps


def mul(a,b):
    out = set()
    for x,y in product(a,b):
        out.symmetric_difference_update([tuple(sorted(x+y))])
    return out


def vertex_axiom(bits):
    """Expand every accepting corner separately before summing."""
    q = {()}
    for i in range(len(bits)):
        p = {()}
        for j,b in enumerate(bits):
            p = mul(p,b if i==j else b^{()})
        q ^= p
    return q


def source_row(indices):
    p = {()}
    for i in indices:
        p = mul(p,{(),(i,)})
    return p


def check_vertices(n,E):
    """Check a formal decomposition into an original row and pair multiples."""
    N,F,rho = doubled(n,E)
    d = 2*n-1
    loads = []
    for v in range(N):
        idx = [i for i,f in enumerate(F) if v in f]
        p = vertex_axiom([rho[i] for i in idx])
        u = v%d
        incident = {i for i,(a,b) in enumerate(E) if u==(a if u<n else n+b)}
        if u<n:
            p ^= source_row(sorted(incident))
        paid = 0
        for term in sorted(p):
            a,b = sorted(set(term))[:2]
            assert {a,b} <= incident
            rest = list(term)
            rest.remove(a)
            rest.remove(b)
            line = {(a,b)}
            for x in rest:
                line = mul(line,{(x,)})
            assert line == {term} and len(term)<=len(idx)
            paid += 1
        loads.append((len(idx),paid))
    for row in rho:
        residual = mul(row,row)^row
        assert residual == {(i[0],i[0]) for i in row if i} | {i for i in row if i}
    assert loads[:d]==loads[d:]
    return loads


def boundary(n,E,t):
    """Minimum number of unique neighbors among t pigeons, by exhaustion."""
    masks = [sum(1<<j for a,j in E if i==a) for i in range(n)]
    result = n
    for S in combinations(masks,t):
        seen = repeated = 0
        for v in S:
            repeated |= seen & v
            seen |= v
        result = min(result,(seen^repeated).bit_count())
    return result


def counts(n,F,chosen):
    degree = [0]*n
    for e in chosen:
        a,b = e
        assert e in F
        degree[a]+=1
        degree[b]+=1
    return degree


def witnesses(n,seed):
    E = graph(n,seed)
    N,F,_ = doubled(n,E)
    assert N==4*n-2 and len(F)==2*len(E)+n-1
    assert all(3<=d<=5 for d in counts(N,set(F),set(F)))
    def side(i):
        return (i//(2*n-1)) ^ int((i%(2*n-1))>=n)
    assert sum(map(side,range(N)))==N//2
    assert all(side(u)!=side(v) for u,v in F)
    # All n original pigeons are in one shore and have at most n-1 neighbors.
    assert {b for a,b in F if a<n}==set(range(n,2*n-1))
    reach = {0}
    while True:
        more = {v for e in F for v in e if reach.intersection(e)}
        if more==reach:
            break
        reach = more
    assert len(reach)==N
    half = N//2
    pi = Random(seed).sample(range(n),n)
    u = pi.index(n-1)
    W = {(a+i,a+n+j) for a in (0,half) for i,j in enumerate(pi) if j<n-1}
    repair = (u,u+half)
    assert repair not in F
    assert counts(N,set(F)|{repair},W|{repair})==[1]*N
    # Flip the three edges of a path between the uncovered twins.
    z = n+next(j for i,j in E if i==u)
    path = {(u,z),(z,z+half),(u+half,z+half)}
    assert W.isdisjoint(path)
    deg = counts(N,set(F),W|path)
    assert all(d%2==1 for d in deg) and deg.count(3)==2
    loads = check_vertices(n,E)
    mins = [boundary(n,E,t) for t in range(1,1+n//3)] if n<=20 else []
    if (n,seed)==(20,4):
        assert mins == [3,2,2,2,1,1]
    if (n,seed)==(12,41):
        assert mins[-1]==0
    print((n,seed),N,len(F),len(E),sum(t for _,t in loads),repair,mins,flush=True)


def tiny():
    # All corner values at the target degrees, including empty neighborhoods.
    for d in range(6):
        f = vertex_axiom([{(i,)} for i in range(d)])
        for u in product((0,1),repeat=d):
            assert sum(all(u[j] for j in term) for term in f)%2==int(sum(u)!=1)
    # All bipartite incidences up to 4 into 3. No expansion condition here.
    files = equations = 0
    for n in range(1,5):
        possible = list(product(range(n),range(n-1)))
        for mask in range(1<<len(possible)):
            E = [e for i,e in enumerate(possible) if mask>>i&1]
            rows = check_vertices(n,E)
            files += 1
            equations += len(rows)
    # Dropping the constant on a vertical fails on the empty local choice.
    # Copying a different load fails at the assignment setting just that bit.
    pol = [{(i,)} for i in range(4)]
    a = {(),(0,),(1,),(2,),(3,)}
    assert () in vertex_axiom(pol+[a^{()}])
    assert (4,) in vertex_axiom(pol+[a^{(3,),(4,)}])
    print('all tiny',files,equations,flush=True)


if __name__=='__main__':
    tiny()
    for n in (6,10,20):
        E = graph(n,37)
        N,F,_ = doubled(n,E)
        total = sum(x[1] for x in check_vertices(n,E))
        print('first',N,len(F),total)
    for sample in [(12,41),(20,4),(20,38),(64,38),(256,37)]:
        witnesses(*sample)
