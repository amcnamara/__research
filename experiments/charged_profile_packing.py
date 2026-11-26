"""Recover unnamed split charge blocks, dualize their profiles, pack them and lift raw witnesses."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from cohomological_private_agreement import split_occurrences


def dot(x, y):
    return (x & y).bit_count() % 2


def affine(rows, n):
    """Binary affine solution offset and independent directions or None."""
    piv = {}
    for a, t in rows:
        while a:
            j = a.bit_length()-1
            if j not in piv:
                piv[j] = (a, t)
                break
            u, v = piv[j]
            a ^= u
            t ^= v
        if not a and t:
            return None

    def extend(w, with_rhs):
        for j in sorted(piv):
            a, t = piv[j]
            w ^= (dot(a, w) ^ (t if with_rhs else 0)) << j
        return w

    return extend(0, True), [extend(1 << i, False) for i in range(n) if i not in piv]


def span(a, generators):
    W = {a}
    for g in generators:
        W |= {w ^ g for w in W}
    return W


def pieces(points, links):
    g = {x: set() for x in points}
    for i, j in links:
        g[i].add(j)
        g[j].add(i)
    groups = []
    unseen = set(points)
    while unseen:
        stack = [min(unseen)]
        part = set()
        while stack:
            v = stack.pop()
            if v in part:
                continue
            part.add(v)
            stack.extend(g[v]-part)
        unseen -= part
        groups.append(part)
    return groups


def make_raw(n, edge_list, k, graphic=False, charge=None, reserve=()):
    """Each numeric symbol gets bits 0, 1, *, then clauses are anonymously renumbered."""
    rows = []
    fields = []
    chosen = []
    next_id = 0

    def symbol(numeric=False):
        nonlocal next_id
        bits = tuple(range(next_id+1, next_id+4))
        next_id += 3
        fields.append(bits)
        rows.append(bits)
        rows.extend((-i,-j) for i,j in combinations(bits,2))
        if numeric:
            rows.append((-bits[2],))
        return bits

    def check(scope, rhs):
        for word in product(range(2), repeat=len(scope)):
            if sum(word)%2 != rhs:
                rows.append(tuple(-a[z] for a,z in zip(scope,word)))

    for _ in range(k):
        paid = [symbol() for _ in edge_list]
        chosen.append(paid)
        for z in paid:
            check([z], 0)
        if not graphic:
            verts = [symbol(True) for _ in range(n)]
            for e, (u,v) in enumerate(edge_list):
                check([verts[u], verts[v], paid[e]], 1)
        else:
            xs = [symbol(True) for _ in edge_list]
            for x,z in zip(xs,paid):
                h = symbol(True)
                check([h],0)
                check([x,z,h],0)
            for v in range(n):
                inc = [xs[e] for e, ends in enumerate(edge_list) if v in ends]
                if inc:
                    while len(inc)>3:
                        partial=symbol(True)
                        check(inc[:2]+[partial],0)
                        inc=[partial]+inc[2:]
                    check(inc, int(v in charge))
    for e in range(len(edge_list)):
        rows.extend((-chosen[i][e][2],-chosen[j][e][2]) for i,j in combinations(range(k),2))
    exterior = None
    if reserve:
        next_id += 1
        exterior = next_id
        rows.extend((-exterior,-block[e][2]) for block in chosen for e in reserve)
    origin, split = split_occurrences(rows)
    rng = Random(428701 + len(split))
    names = list(origin)
    rng.shuffle(names)
    rename = dict(zip(origin, names))
    output = [tuple(rename[abs(t)] if t>0 else -rename[-t] for t in c) for c in split]
    rng.shuffle(output)
    port = next((rename[i] for i, v in origin.items() if v == exterior), None)
    return output, port


def parse(clauses):
    copy_arcs = [c for c in clauses if len(c)==2 and min(c)<0<max(c)]
    succ = {-min(c):max(c) for c in copy_arcs}
    assert len(succ)==len(copy_arcs)==len(set(succ.values()))
    assert set(succ)==set(succ.values())
    owner = {}
    for node in sorted(succ):
        if node in owner:
            continue
        v = node
        while v not in owner:
            owner[v] = node
            v = succ[v]
        assert v == node
    raw = Counter()
    use = Counter()
    for c in clauses:
        if len(c)==2 and min(c)<0<max(c):
            continue
        raw[tuple(sorted(owner[abs(t)] if t>0 else -owner[-t] for t in c))] += 1
        use.update(abs(t) for t in c)
    assert set(use)==set(owner) and set(use.values())=={1}
    assert all(v%3==0 for v in raw.values())
    groups = [tuple(c) for c in raw if len(c)==3 and min(c)>0]
    domain = {x:i for i,C in enumerate(groups) for x in C}
    assert len(domain)==3*len(groups)
    involved={-t for c in raw if len(c)==3 and max(c)<0 for t in c}
    states = []
    for C in groups:
        nums = sorted(set(C) & involved)
        star = set(C)-involved
        assert len(nums)==2 and len(star)==1
        states.append(tuple(nums)+tuple(star))
        assert all(tuple(sorted((-a,-b))) in raw for a,b in combinations(C,2))
    is_star = {C[2] for C in states}
    outside = set(owner.values())-set(domain)
    banned = defaultdict(set)
    locked = set()
    conflicts = set()
    public = defaultdict(set)
    for c in raw:
        if c in groups:
            continue
        assert max(c)<0
        ls = [-v for v in c]
        if len(ls)==2 and all(v in domain for v in ls) and domain[ls[0]]==domain[ls[1]]:
            continue
        if len(ls)==1 and ls[0] in is_star:
            locked.add(domain[ls[0]])
        elif len(ls)==2 and all(v in is_star for v in ls):
            conflicts.add(tuple(sorted(domain[v] for v in ls)))
        elif len(ls)==2 and any(v in outside for v in ls):
            p, z = sorted(ls,key=lambda v:v not in outside)
            assert p in outside and z in is_star
            public[p].add(domain[z])
        else:
            assert all(z in domain and z not in is_star for z in ls)
            items = sorted((domain[z],states[domain[z]].index(z)) for z in ls)
            inds, bits = zip(*items)
            assert len(set(inds))==len(inds)
            banned[inds].add(bits)
    checks=[]
    for scope, forbidden in banned.items():
        rhs = [d for d in range(2) if forbidden == {
            a for a in product(range(2), repeat=len(scope)) if sum(a)%2!=d}]
        assert len(rhs)==1
        checks.append((scope,rhs[0]))
    blocks = pieces(range(len(states)), [(v,w) for sc,_ in checks for v,w in combinations(sc,2)])
    paid = set(range(len(states)))-locked
    assert all(a in paid and b in paid for a,b in conflicts)
    resources = pieces(paid, conflicts)
    for C in resources:
        assert all(tuple(sorted((i,j))) in conflicts for i,j in combinations(C,2))
        assert all(len(C&B)==1 for B in blocks)
    assert set(public)==outside
    for affected in public.values():
        assert all(not C&affected or C<=affected for C in resources)
    return owner, states, checks, blocks, resources, public


def extract(block, checks, resources, capacity):
    rows=[a for a in checks if a[0][0] in block]
    columns={e:sum((e in sc)<<j for j,(sc,_) in enumerate(rows)) for e in block}
    b=sum(t<<j for j,(_,t) in enumerate(rows))
    system=affine([(a,0) for a in columns.values()]+[(b,1)],len(rows))
    assert system is not None
    off, directions = system
    costs=[]
    for C in resources:
        e=next(iter(C&block))
        hit=columns[e]
        sels=[j for j in range(len(rows)) if hit>>j&1]
        zero=affine([(sum(((z>>j)&1)<<l for l,z in enumerate(directions)),(off>>j)&1)
                     for j in sels],len(directions))
        if zero is None:
            costs.append((1,0))
            continue
        vecs={sum(((z>>j)&1)<<l for l,z in enumerate(directions)) for j in sels}-{0}
        assert len(vecs)<=1  # row rank <=1 is exactly this equality over F2
        j=next((j for j in sels if any((z>>j)&1 for z in directions)), None)
        costs.append((0,0) if j is None else ((off>>j)&1,next(iter(vecs))))
    D0=sum(v<<j for j,(v,_) in enumerate(costs))
    DU=[sum(((f>>i)&1)<<j for j,(_,f) in enumerate(costs)) for i in range(len(directions))]
    unavailable=[(1<<j,0) for j in range(len(resources)) if not capacity>>j&1]
    sol=affine([(a,0) for a in DU]+[(D0,1)]+unavailable,len(resources))
    return span(D0, DU),set() if sol is None else span(*sol)


def pack(profiles, capacity):
    def step(remaining, available):
        if not remaining:
            return []
        for x in sorted(remaining[0],key=int.bit_count):
            if x&~available:
                continue
            rest=step(remaining[1:],available^x)
            if rest is not None:
                return [x]+rest
        return None
    return step(profiles,capacity)


def verify_formula(clauses, port, want, exact, threshold=None):
    owner, states, checks, blocks, resources, public = parse(clauses)
    public_true={owner[port]} if port and want else set()
    disabled=set().union(*(public[z] for z in public_true))
    cap=sum((not(C&disabled))<<j for j,C in enumerate(resources))
    ans=[extract(B,checks,resources,cap) for B in blocks]
    D,X=ans[0]
    assert all((D,X)==z for z in ans)
    best=min((cap&x).bit_count() for x in D)
    if threshold is not None:
        assert best==threshold
    selected=pack([X]*len(blocks),cap)
    assert (selected is not None)==exact
    if selected is not None:
        val={z:z in public_true for z in public}
        for B,choice in zip(blocks,selected):
            stars={next(iter(C&B)) for j,C in enumerate(resources) if choice>>j&1}
            equations=[(sum(1<<e for e in scope),t) for scope,t in checks
                       if scope[0] in B and not (set(scope)&stars)]
            w=affine(equations,len(states))[0]
            for e in B:
                z=2 if e in stars else (w>>e)&1
                for i,bit in enumerate(states[e]):
                    val[bit]=i==z
        assert all(any(val[owner[abs(t)]]==(t>0) for t in c) for c in clauses)
    return len(clauses),len(X),best


def color_tests():
    out=[]
    for n in (4,5):
        graph=list(combinations(range(n),2))
        edges=[]
        reserve=[]
        size=n
        for u,v in graph:
            reserve.extend([len(edges),len(edges)+1])
            edges.extend(((u,size),(size,size+1),(size+1,v)))
            size+=2
        clauses,port=make_raw(size,edges,2,reserve=reserve)
        # Large subdivided cut spaces are not enumerated; the smaller equivalent
        # hard word below is fully checked. Recover and verify all raw clauses here.
        owner, states, checks, blocks, resources, public = parse(clauses)
        assert len(blocks)==2 and len(resources)==len(edges)
        vals0 = explicit_colors(clauses, owner, states, checks, blocks, resources, public, port, False)
        assert vals0
        ans1 = any(all(c[u]!=c[v] for u,v in graph) for c in product(range(4),repeat=n))
        assert ans1 == (n==4)
        assert verify_formula(clauses,port,True,ans1,3)[1] == 1 << (n-1)
        small,_=make_raw(n,graph,2)
        raw_count,xcount,best=verify_formula(small,None,False,n==4,3)
        out.append((n,len(clauses),raw_count,xcount,best))
    return out


def explicit_colors(clauses,owner,states,checks,blocks,resources,public,port,reserve):
    # Search a common 4-colouring directly on the decoded rows (sparse, no affine
    # support enumeration). Arbitrary numeric bit renamings are absorbed by the
    # two private systems when constructing a full witness below.
    pairs=[]
    for B in blocks:
        triples=[list(sc) for sc,_ in checks if len(sc)==3 and sc[0] in B]
        paid=set().union(*(C&B for C in resources))
        by_resource={}
        for sc in triples:
            z=next(iter(set(sc)&paid))
            by_resource[next(i for i,C in enumerate(resources) if z in C)]=tuple(v for v in sc if v!=z)
        pairs.append(by_resource)
    graph=pairs[0]
    verts=set().union(*(set(t) for t in graph.values()))
    adj={v:set() for v in verts}
    for u,v in graph.values():
        adj[u].add(v);adj[v].add(u)
    # A 2-degenerate subdivision can be colored greedily in reverse order.
    ordering=[]
    left=set(verts)
    while left:
        v=min(left,key=lambda a:len(adj[a]&left))
        assert len(adj[v]&left)<=2
        ordering.append(v);left.remove(v)
    col={}
    for v in reversed(ordering):
        col[v]=next(c for c in range(3) if c not in {col[w] for w in adj[v] if w in col})
    val={owner[port]:reserve}
    for i,B in enumerate(blocks):
        stars={next(iter(resources[e]&B)) for e,(a,b) in graph.items() if not ((col[a]^col[b])>>i&1)}
        eq=[(sum(1<<e for e in sc),t) for sc,t in checks if sc[0] in B and not set(sc)&stars]
        words=affine(eq,len(states))
        assert words is not None
        w=words[0]
        for e in B:
            v=2 if e in stars else (w>>e)&1
            val.update({z:j==v for j,z in enumerate(states[e])})
    return all(any(val[owner[abs(t)]]==(t>0) for t in c) for c in clauses)


def flow_tests():
    g=[(0,2),(2,1),(0,3),(3,1)]
    clauses,port=make_raw(4,g,2,graphic=True,charge={0,1},reserve={0})
    good=verify_formula(clauses,port,False,True,2)
    bad=verify_formula(clauses,port,True,False,1)
    checks=0
    # Fano and dual Fano: verify all unit capacity submasks.
    X={z for z in range(64) if sum_xor(z)==7}
    D={d for d in range(64) if all(dot(d,x)==1 for x in X)}
    for cap in range(64):
        bound=min((cap&d).bit_count() for d in D)
        assert (pack([X]*bound,cap) is not None and pack([X]*(bound+1),cap) is None)
        checks+=1
    assert min(x.bit_count() for x in X)==2 and pack([D,D],63) is None
    cols=[[i for i in range(3) if t>>i&1] for t in range(1,7)]
    fano,_=make_raw(3,cols,3,graphic=True,charge={0,1,2})
    assert verify_formula(fano,None,False,True,3)[2]==3
    return good,bad,checks,len(fano)


def sum_xor(x):
    a=0
    for i in range(6):
        if x>>i&1:a^=i+1
    return a


def canonical_tests():
    n=4
    sub={frozenset({0})}
    frontier=sub.copy()
    while frontier:
        enlarged={frozenset(set(U)|{x^v for x in U})
                  for U in frontier for v in range(1 << n) if v not in U}
        frontier=enlarged-sub
        sub|=frontier
    cosets={frozenset(v^x for x in U) for U in sub for v in range(1<<n) if v not in U}
    answers=[]
    for X in cosets:
        tag=1 << n
        V={v^next(iter(X)) for v in X} | {tag|v for v in X}
        circuits=[v for v in V if v and not any(w and w!=v and w&v==w for w in V)]
        comp=tag
        while True:
            previous=comp
            for v in circuits:
                if v&comp:comp|=v
            if previous==comp:break
        tagged=[v for v in circuits if v&tag]
        assert span(0,tagged)=={v for v in V if not v&~comp}
        can=frozenset(v for v in X if not v&~comp)
        up=frozenset(s for s in range(1<<n) if any(v&s==v for v in X))
        blocker=frozenset(d for d in range(1<<n) if all(dot(x,d) for x in X))
        answers.append((can,up,X,blocker))
    equivalent_distinct=0
    for c,u,x,d in answers:
        for v,w,y,e in answers:
            assert (c==v)==(u==w)
            assert (u<=w)==all(a&b for a in x for b in e)
            equivalent_distinct+=c==v and x!=y
    return len(cosets),len(answers)**2,equivalent_distinct


def inclusion_examples():
    results=[]
    for n in (4,5):
        edges=list(combinations(range(n),2))
        cut_raw,_=make_raw(n,edges,2)
        # All incident parities are zero; the total edge parity is one.
        join_raw,_=make_raw(n+1,[tuple(e)+(n,) for e in edges],2,graphic=True,charge={n})
        for raw,which in ((cut_raw,0),(join_raw,1)):
            _,_,checks,blocks,rs,_=parse(raw)
            # Resource names are anonymous in either input. These small examples
            # have symmetric relabelings, checked below using the original graph.
            D,X=extract(blocks[0],checks,rs,(1<<len(rs))-1)
            if which==0: counts=(len(D),len(X))
            else: assert counts==(len(X),len(D))
        m=len(edges)
        X={sum((1^((s>>i^s>>j)&1))<<e for e,(i,j) in enumerate(edges)) for s in range(1<<n)}
        D={d for d in range(1<<m) if all(dot(d,x)==1 for x in X)}
        subset=all(any(d&x==d for d in D) for x in X)
        assert subset==(n==5)
        results.append((len(cut_raw),len(join_raw),subset))
    return results


if __name__=='__main__':
    print('raw proper-color instances and recovered bounds',color_tests())
    print('raw flow yes/no and Fano capacity profiles',flow_tests())
    print('affine cosets, ordered equality/inclusion tests, unequal but equivalent presentations',canonical_tests())
    print('actual raw dual profile sizes and inclusion decisions',inclusion_examples())
