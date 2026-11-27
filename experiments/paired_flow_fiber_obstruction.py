"""Exact hexagonal substitutions giving a pinned Tutte-flow fiber on connected YES inputs."""

from collections import Counter
from itertools import combinations, product

from paired_forest_states import (
    BAD, GOOD, Triangulation, bipyramid, cycles, decode, find_cycle, oriented_faces, refine, successors,
)


SPLIT = (35,42,44,50,6,11,35,58,24,54,11,28,56,10,58,36,60,31,14,62,64,37,16,34,
         30,48,32,20,8,46,51,38,52,12,21,18,9,22,25,45,43,39,23,26,59,55,57,40,65,
         17,29,27,15,33,63,13,61,41,49,19,53,7,47)


def hole(g,center):
    omitted = {center}
    ring = []
    tri = g.faces[center]
    for a,b in zip(tri,tri[1:]+tri[:1]):
        ids = g.incident[tuple(sorted((a,b)))]
        other, = set(ids)-{center}
        omitted.add(other)
        v, = set(g.faces[other])-{a,b}
        ring.extend((a,v))
    assert len(set(ring))==6
    return omitted,ring


def chords(g,center):
    omitted,ring = hole(g,center)
    available = {tuple(sorted(e)) for i,t in enumerate(g.faces) if i not in omitted
                 for e in combinations(t,2)}
    return {tuple(sorted((ring[i],ring[j]))) for i,j in combinations(range(6),2)
            if j-i not in (1,5) and tuple(sorted((ring[i],ring[j]))) in available}


class Flow:
    def __init__(self,g,root,thirds,tail):
        self.g,self.root,self.thirds,self.tail = g,root,thirds,tail
        self.loc = {frozenset(t):i for i,t in enumerate(g.faces)}
        tree = {tail[t]:w for t,w in thirds.items()}
        black = {*thirds, frozenset(g.faces[root])}
        assert len(tree)==len(thirds)==g.n-3
        assert set(tree)==set(range(g.n))-set(g.faces[root])
        assert all(sum(frozenset(g.faces[i]) in black for i in ijs)==1 for ijs in g.incident.values())
        assert not find_cycle(tree)
        end = {}
        for t,w in thirds.items():
            a, = t-{w,tail[t]}
            end[t] = a
        assert set(end.values())==set(tree)
        self.arrows = tree


def seed(g,root,d,bits):
    indexed = oriented_faces(g,root)
    tri = list(indexed.values())
    cs = cycles(tri,d)
    tail = {frozenset(tri[j]):e[b] for c,b in zip(cs,bits) for e in c for j in (e[2],)}
    return Flow(g,root,dict(zip(map(frozenset,tri),d)),tail)


def boundary_map(flow):
    _,ring = hole(flow.g,flow.root)
    ends = {}
    for q in ring[1::2]:
        v = q
        while v in flow.arrows:
            v = flow.arrows[v]
        ends[q] = v
    return ends


def insert_flow(host,center,guest):
    omitted,r = hole(host.g,center)
    removed,q = hole(guest.g,guest.root)
    assert not chords(host.g,center)
    assert all(host.arrows[u] in r[1::2] for u in r[::2])
    assert {host.tail[frozenset(host.g.faces[i])] for i in omitted-{center}}==set(r[::2])
    children = boundary_map(guest)
    for start in (1,3,5):
        for sign in (1,-1):
            remap = {v:r[(start+sign*j)%6] for j,v in enumerate(q)}
            if all(remap[v]==host.arrows[remap[u]] for u,v in children.items()):
                break
        else:
            continue
        break
    else:
        raise AssertionError("the two boundary exit maps do not agree")
    label = host.g.n
    for v in range(guest.g.n):
        if v not in remap:
            remap[v] = label
            label += 1
    def mapped(face):
        return frozenset(remap[v] for v in face)
    faces = [t for i,t in enumerate(host.g.faces) if i not in omitted]
    faces.extend(tuple(remap[v] for v in t) for i,t in enumerate(guest.g.faces) if i not in removed)
    root = faces.index(host.g.faces[host.root])
    d = {t:v for t,v in host.thirds.items() if host.loc[t] not in omitted}
    a = {t:host.tail[t] for t in d}
    for t,w in guest.thirds.items():
        if guest.loc[t] not in removed:
            d[mapped(t)] = remap[w]
            a[mapped(t)] = remap[guest.tail[t]]
    return Flow(Triangulation(faces),root,d,a),remap


def check_sphere(g):
    nb = {v:set() for v in range(g.n)}
    for a,b in g.incident:
        nb[a].add(b)
        nb[b].add(a)
    faces = set(map(frozenset,g.faces))
    assert len(faces)==len(g.faces)==2*g.n-4
    assert all(len(adj)%2==0 for adj in nb.values())
    assert all(frozenset((a,b,c)) in faces for a,b in g.incident for c in nb[a]&nb[b])
    # Every vertex link is a single cycle. The connected closed surface has Euler characteristic two.
    for v,adj in nb.items():
        link = {u:set() for u in adj}
        for t in g.faces:
            if v in t:
                a,b = set(t)-{v}
                link[a].add(b)
                link[b].add(a)
        assert all(len(row)==2 for row in link.values())
        stack = [next(iter(link))]
        seen = set(stack)
        while stack:
            add = link[stack.pop()]-seen
            seen.update(add)
            stack.extend(add)
        assert seen==adj
    stack = [0]
    seen = {0}
    while stack:
        add = nb[stack.pop()]-seen
        seen.update(add)
        stack.extend(add)
    assert len(seen)==g.n


def physical_route(flow):
    tri = list(oriented_faces(flow.g,flow.root).values())
    ds = [flow.thirds[frozenset(t)] for t in tri]
    cs = cycles(tri,ds)
    signs = []
    for c in cs:
        bit, = [b for b in range(2) if all(flow.tail[frozenset(tri[j])]==e[b] for e in c for j in (e[2],))]
        signs.append(bit)
    return decode(flow.g,flow.root,list(oriented_faces(flow.g,flow.root)),tri,cs,signs,
                  tuple(sorted(flow.g.faces[flow.root][:2])))


def two_deletions(adj):
    # Breadth first search with bitsets for every pair of deleted vertices.
    rows = [sum(1<<w for w in row) for row in adj]
    all_sites = (1<<len(rows))-1
    for i,j in combinations(range(len(rows)),2):
        left = all_sites ^ (1<<i) ^ (1<<j)
        stack = left & -left
        left ^= stack
        while stack:
            bit = stack & -stack
            new = rows[bit.bit_length()-1] & left
            stack = (stack ^ bit) | new
            left ^= new
        assert not left


def assembled(k):
    small = refine(bipyramid(4))
    leaf = seed(small,22,GOOD,(0,0,0))
    assert chords(small,22)=={(13,14)}
    large = refine(small)
    split = seed(large,17,SPLIT,(1,1,0))
    assert not any(chords(large,j) for j in (17,114,82))
    ports = [frozenset(large.faces[j]) for j in (114,82)]
    rings = [set(hole(large,j)[1]) for j in (17,114,82)]
    assert all(x.isdisjoint(y) for x,y in combinations(rings,2))
    host = split
    holes = ports.copy()
    for _ in range(k-2):
        h = holes.pop()
        host,rename = insert_flow(host,host.loc[h],split)
        holes.extend(frozenset(rename[v] for v in t) for t in ports)
    leaves = []
    tri = list(oriented_faces(small,22).values())
    for h in holes:
        host,rename = insert_flow(host,host.loc[h],leaf)
        alternative = {frozenset(rename[v] for v in tri[j]):rename[BAD[j]] for j in range(3)}
        leaves.append(alternative)
    return host,leaves


def feasible_switches(flow,variable):
    # Other faces are pinned. The remaining multiset of third vertices is exactly prescribed.
    remain = Counter(flow.thirds[t] for t in variable)
    return [p for p in product(*(sorted(t) for t in variable)) if Counter(p)==remain]


def cases(k):
    flow,leaves = assembled(k)
    check_sphere(flow.g)
    if k==2:
        primal = [set() for _ in range(flow.g.n)]
        dual = [set() for _ in flow.g.faces]
        for (u,v),(a,b) in flow.g.incident.items():
            primal[u].add(v)
            primal[v].add(u)
            dual[a].add(b)
            dual[b].add(a)
        two_deletions(primal)
        two_deletions(dual)
    assert len(physical_route(flow))==2*flow.g.n-4
    for alt in leaves:
        good = tuple(flow.thirds[t] for t in alt)
        assert set(feasible_switches(flow,alt))=={good,tuple(alt.values())}
    assert all(not set.union(*(set(t) for t in x)).intersection(set.union(*(set(t) for t in y)))
               for x,y in combinations(leaves,2))
    wins = []
    tri = list(oriented_faces(flow.g,flow.root).values())
    for bits in product(range(2),repeat=k):
        d = flow.thirds.copy()
        for bit,alt in zip(bits,leaves):
            if bit:
                d.update(alt)
        third = [d[frozenset(t)] for t in tri]
        cs = cycles(tri,third)
        # A local cycle in both orientations of a single surviving D-component rules out the flow.
        impossible = any(all(find_cycle(successors([c],third,(b,))) for b in (0,1)) for c in cs)
        assert impossible==any(bits)
        wins.append(not impossible)
    assert sum(wins)==1
    return flow.g.n,len(wins),sum(wins)


if __name__=="__main__":
    for k in (2,3,4):
        print("leaves, vertices, pinned flows, orientable flows", k,*cases(k))
