"""Positive clause wires, polyhedral completion across a bridge, and full-parity strand transport."""

from collections import Counter, defaultdict
from itertools import combinations, product

from conditioning_dimer_face_parities import chamber, count_evidence, expanded_control, geometry, insert, trace
from face_score_rank import components, edge, matchings, neighbors


HEPT = [(i,(i+1)%7,7+(i+1)%7,7+i) for i in range(7)]
HEPT = [HEPT[0], tuple(range(7)), HEPT[6], *HEPT[1:6], tuple(range(7,14))]
REPORT = [(1,0,12,7),(2,1,0,4,3),(11,4,0,12,13),(5,7,1,2,8,6),
          (3,2,8,9),(5,6,9,3,4,11,10),(10,5,7,12,13),(6,8,9),(10,11,13)]


def clauses():
    ring = [edge(i,(i+1)%6) for i in range(6)]
    adj = neighbors(ring,set(range(6)))
    for a,b,c in product(range(2),repeat=3):
        free = {i for i,x in enumerate((a,a,b,b,c,c)) if not x}
        even = sum(len(m)%2==0 for m in matchings(adj,free))
        slack = sum(a+b+s==1 for s in range(2))
        assert even*slack == int(a+b+c==1)
    diamond = [e for e in combinations(range(4),2) if e not in [(0,1),(0,2)]]
    for a,b in product(range(2),repeat=2):
        free = set(range(4))-{i for i,v in enumerate([a,b]) if v}
        assert len(list(matchings(neighbors(diamond,set(range(4))),free))) == int(a==b)


def printed_clause():
    faces=[(0,1,9,8),(0,5,4,3,2,1),(0,8,11,7,14,13,3,4,16,18,17,5),
           (1,2,12,15,6,10,9),(2,3,13,12),(4,5,17,19,16),(8,9,10,11),
           (10,6,7,11),(12,13,14,15),(14,7,6,15),(16,19,18),(17,18,19)]
    sites, dual=geometry(faces)
    forbidden={(8,9),(12,13),(16,18)}
    fibers=Counter()
    for m in matchings(neighbors(dual,sites),sites):
        if forbidden & m or any(sum(e in m for e in edges_of(faces[f]))%2 for f in [1,6,8]):
            continue
        fibers[tuple(int(e in m) for e in [(0,8),(2,12),(4,16)])]+=1
    assert fibers==Counter({(1,0,0):1,(0,1,0):1,(0,0,1):1})


def edges_of(f):
    return [edge(a,b) for a,b in zip(f,f[1:]+f[:1])]


def wheels(faces, protected):
    out, targets = [], {}
    fresh = max(v for f in faces for v in f)+1
    for j,f in enumerate(faces):
        if j in protected:
            targets[j] = len(out)
            out.append(f)
            continue
        ring = list(range(fresh,fresh+len(f)))
        hub = fresh+len(f)
        fresh = hub+1
        for i,v in enumerate(f):
            nxt = (i+1)%len(f)
            out += [(v,f[nxt],ring[nxt],ring[i]), (hub,ring[i],ring[nxt])]
    return out,targets


def doubled_truncation(faces,signal):
    """A separate physical port for each end of each copy of a coarse edge."""
    incidence = defaultdict(list)
    for f, cycle in enumerate(faces):
        for e in edges_of(cycle):
            incidence[e].append(f)
    assert all(len(s)==2 for s in incidence.values())
    copies, dormant, digons = {},[],[]
    n = 0
    for e, (f,g) in incidence.items():
        copies[(e,f)] = copies[(e,g)] = n
        n += 1
        if e not in signal:
            copies[(e,g)] = n
            dormant.extend([(e,n-1),(e,n)])
            digons.append((e, n-1,n))
            n += 1
    endpoint = {}
    ring_edges = defaultdict(set)
    def port(v,j):
        return endpoint.setdefault((v,j),len(endpoint))
    def expand(vertices,link_ids):
        expanded = []
        for k,v in enumerate(vertices):
            incoming = port(v,link_ids[k-1])
            outgoing = port(v,link_ids[k])
            ring_edges[v].add(edge(incoming,outgoing))
            expanded += [incoming,outgoing]
        return tuple(expanded)
    physical = []
    for f,cycle in enumerate(faces):
        physical.append(expand(cycle,[copies[e,f] for e in edges_of(cycle)]))
    for e,j,k in digons:
        physical.append(expand(e,[j,k]))
    rim = {}
    for v,es in ring_edges.items():
        sites = {u for e in es for u in e}
        adj = neighbors(es,sites)
        start = min(sites)
        walk = [start]
        before,now = start,min(adj[start])
        while now!=start:
            walk.append(now)
            nxt, = adj[now]-{before}
            before,now = now,nxt
        assert len(sites)==len(walk)
        rim[v] = len(physical)
        physical.append(tuple(walk))
    bans = {edge(port(u,j),port(v,j)) for (u,v),j in dormant}
    wire = {e:edge(*(port(v,copies[e,incidence[e][0]]) for v in e)) for e in signal}
    return physical,rim,bans,wire


def bridge_control():
    base = [(0,4,1,3),(1,2,3),(2,0,3)]
    faces = base + [tuple(v+5 for v in f) for f in base] + [(4,1,2,0,4,9,6,7,5,9)]
    signal = set(e for f in faces for e in edges_of(f))
    vs = set(range(10))
    assert components(signal-{(4,9)},vs)==2
    targets = (0,3)
    full,old_face = wheels(faces,targets)
    coarse = set(e for f in full for e in edges_of(f))
    cv = {v for e in coarse for v in e}
    for a,b in combinations(cv,2):
        left = cv-{a,b}
        assert components([e for e in coarse if left.issuperset(e)],left)==1
    physical,rim,bans,wire = doubled_truncation(full,signal)
    sites,dual = geometry(physical)
    assert all(len(physical[rim[v]])%2 == int(v in vs) for v in cv)
    for v in cv-vs:
        bans.add(edge(*physical[rim[v]][:2]))
    available = set(dual)-bans
    # The remaining auxiliary rings are paths: each has a unique completion.
    active = set(u for v in vs for u in physical[rim[v]])
    for v in cv-vs:
        nodes=set(physical[rim[v]])
        assert len(list(matchings(neighbors([e for e in available if nodes.issuperset(e)],nodes),nodes)))==1
    raw = list(matchings(neighbors(signal,vs),vs))
    predicted = Counter((m,tuple(sum(e in m for e in edges_of(faces[j]))%2 for j in targets)) for m in raw)
    got=Counter()
    adj=neighbors([e for e in available if active.issuperset(e)],active)
    for m in matchings(adj,active):
        def parity(f):
            return sum(e in m for e in edges_of(physical[f]))%2
        if any(parity(rim[v])!=((len(physical[rim[v]])-1)//2)%2 for v in vs):
            continue
        contracted=frozenset(e for e,w in wire.items() if w in m)
        got[(contracted,tuple(parity(old_face[j])^(len(faces[j])%2) for j in targets))]+=1
    assert got == predicted
    return len(sites),len(raw)


def reporter_control():
    faces,pins,_ = expanded_control()
    fields = []
    assert count_evidence(faces,pins,fields)==3
    used = Counter(e for m in fields for e in m)
    chosen = next(e for e,count in used.items() if count == 1)
    u,v=chosen
    vs,dual=geometry(faces)
    other=sorted(neighbors(dual,vs)[u]-{v})
    nf,where,alias=insert(faces,u,{v:3, **dict(zip(other,[6,8]))},REPORT,9)
    if where[4] in pins:
        pins[where[4]] ^= 1
    for f,t in {0:0,2:1,6:0,8:1}.items():
        pins[where[f]]=t
    assert trace(nf)[2]==1 and len(nf[where[1]])==5
    result=[]
    assert count_evidence(nf,pins,result)==3
    assert all((alias[chosen] in m) == (sum(e in m for e in edges_of(nf[where[1]]))%2) for m in result)
    assert sum(alias[chosen] in m for m in result)==1


if __name__=='__main__':
    clauses()
    printed_clause()
    chamber(HEPT,0,(1,6,7),{3:1,4:0,5:0,6:0}, {(1,):[269],(6,):[269],(7,):[141]},
            [((1,1),(6,1)),((1,0),(7,2)),((6,2),(7,0))])
    chamber(REPORT,9,(3,6,8),{0:0,2:1,6:0,8:1}, {(3,):[278],(6,):[284],(8,):[284]},
            [((3,4),(8,4)),((3,5),(6,5)),((6,7),(8,7))])
    n,m=bridge_control()
    reporter_control()
    print(f'All eight clause inputs, both pole tables, and {m} exact lifts across a bridge on {n} physical vertices passed.')
    print('A final single-strand pentagonal reporter recovered the chosen representative link on all three physical solutions.')
