"""Direct graph-homomorphism checks for the unique ternary clock compiler."""
from collections import Counter, deque
from itertools import combinations, product
from random import Random

from one_overlap_packing import scalar


def rotate(word, phase):
    return tuple((x+phase) % 3 for x in word)


class Digraph:
    def __init__(self):
        self.size = 0
        self.arcs = set()

    def vertex(self):
        vertex = self.size
        self.size += 1
        return vertex

    def tie(self, u, v):
        if u != v:
            self.arcs.update(((u,v),(v,u)))

    def gadget(self, ports, representatives):
        rows = list(representatives)
        dimension = len(rows)
        vertices = {p:self.vertex() for p in product(range(3),repeat=dimension)}
        origin = (0,)*dimension
        for p,u in vertices.items():
            for i in range(dimension):
                nxt = list(p)
                nxt[i] = (nxt[i]+1) % 3
                self.arcs.add((u,vertices[tuple(nxt)]))
        for i,j in combinations(range(dimension),2):
            nxt = tuple(int(k in (i,j)) for k in range(dimension))
            self.arcs.add((vertices[origin],vertices[nxt]))
        for i,port in enumerate(ports):
            self.tie(port,vertices[tuple(row[i] for row in rows)])
        return vertices


def homomorphisms(graph, pins=None):
    # Arc consistency and complete branching. No polymorphism result is assumed.
    neighbors = [[] for _ in range(graph.size)]
    for u,v in graph.arcs:
        neighbors[u].append((v,1))
        neighbors[v].append((u,-1))
    masks = {step:[sum(1 << y for y in range(3) if any((dom>>x)&1 and
                        y in (x,(x+step)%3) for x in range(3))) for dom in range(8)]
             for step in (-1,1)}

    def search(domains,changed):
        pending = deque(changed)
        while pending:
            u = pending.popleft()
            for v,step in neighbors[u]:
                reduced = domains[v] & masks[step][domains[u]]
                if not reduced:
                    return
                if reduced != domains[v]:
                    domains[v] = reduced
                    pending.append(v)
        if all(d.bit_count()==1 for d in domains):
            yield tuple(d.bit_length()-1 for d in domains)
            return
        u = min((i for i,d in enumerate(domains) if d.bit_count()>1),
                key=lambda i:(domains[i].bit_count(),-len(neighbors[i])))
        for x in range(3):
            if (domains[u]>>x)&1:
                trial = domains.copy()
                trial[u] = 1 << x
                yield from search(trial,[u])

    start = [7]*graph.size
    for i,x in (pins or {}).items():
        start[i] = 1 << x
    yield from search(start,range(graph.size))


def bare_powers():
    counts = []
    for m in range(5):
        graph = Digraph()
        verts = graph.gadget([], [()] * m)
        solutions = list(homomorphisms(graph))
        assert set(solutions) == {(a,)*graph.size for a in range(3)} | {
            tuple((a+p[i])%3 for p in verts) for a in range(3) for i in range(m)}
        counts.append(len(solutions))
    return counts


def tables():
    # All diagonal-plus-rotation invariant ternary tables having up to two
    # nonconstant orbits. Check the number of complete internal extensions.
    reps = [p for p in product(range(3),repeat=3) if p[0]==0 and any(p)]
    count = 0
    for m in range(3):
        for chosen in combinations(reps,m):
            graph = Digraph()
            ports = [graph.vertex() for _ in range(3)]
            graph.gadget(ports,chosen)
            words = Counter(tuple(x[i] for i in ports) for x in homomorphisms(graph))
            expected = {rotate(p,a) for p in ((0,0,0),)+chosen for a in range(3)}
            assert words == dict.fromkeys(expected,1)
            count += 1
    return count


def marginals():
    rng = Random(361)
    count = 0
    for m in range(1,5):
        points = list(product(range(3),repeat=m))
        probes = [(0,)*m] + [tuple(int(i==j) for i in range(m)) for j in range(m)]
        for sample in range(60):
            mu = [[rng.randrange(5) for _ in range(3)] for _ in range(m+1)]
            if sample%2:
                mu = [[part[0]]*3 for part in mu]
            def uniform(p):
                bins = [mu[0][r]+sum(mu[i+1][(r-p[i])%3] for i in range(m)) for r in range(3)]
                return min(bins)==max(bins)
            assert all(uniform(p) for p in probes) == all(uniform(p) for p in points)
            assert all(uniform(p) for p in probes) == all(len(set(row))==1 for row in mu)
            count += 1
    return count


def physical_control():
    graph = Digraph()
    a,s,x,y,z = [graph.vertex() for _ in range(5)]
    for bit in (x,y):
        graph.gadget((a,s,bit), ((0,1,0),(0,1,1)))
    graph.gadget((a,x,y,z), ((0,0,1,0),(0,1,0,0),(0,1,1,1)))
    graph.arcs.add((a,s))
    for bit in (x,y,z):
        graph.arcs.add((a,bit))
    models = list(homomorphisms(graph))
    assert len(models)==15
    active = [h for h in models if h[a]==0 and h[s]==1]
    assert {(h[x],h[y],h[z]) for h in active} == {(b,c,b*c) for b,c in product(range(2),repeat=2)}
    # Check every single graph vertex on the anchored correlation face is
    # affine in 1,x,y,xy. Every binary function of two bits has this property.
    for v in range(graph.size):
        for phase in range(3):
            table = {(h[x],h[y]): int(h[v]==phase) for h in active}
            d0 = table[0,0]; dx = table[1,0]-d0; dy = table[0,1]-d0
            dq = table[1,1]-d0-dx-dy
            assert all(d0+dx*h[x]+dy*h[y]+dq*h[z]==int(h[v]==phase) for h in active)
    # Verify real physical one-overlap and full positive partition.
    n = graph.size
    edges = {tuple(sorted((3*v+i,3*v+j))) for v in range(n) for i,j in combinations(range(3),2)}
    edges.update(tuple(sorted((3*u+i,3*v+(i-1)%3))) for u,v in graph.arcs for i in range(3))
    edges.add((3*a,3*s))
    near = [i for v in range(n) for i in range(3)]
    h = active[0]
    proper = [(i-h[v])%3 for v in range(n) for i in range(3)]
    assert sum(near[u]==near[v] for u,v in edges)==1
    assert all(proper[u]!=proper[v] for u,v in edges)
    rows,flow = scalar(sorted(edges),near)
    assert flow.count(0)==1
    for label in (2,3):
        assert all(sum(flow[v] in (0,label) for v in row)==1 for row in rows)
    rows2,flow2 = scalar(sorted(edges),proper)
    assert rows==rows2 and all(set(flow2[v] for v in row)=={1,2,3} for row in rows)
    graph.tie(z,s)
    assert len(list(homomorphisms(graph)))==6
    graph.tie(x,a)
    assert len(list(homomorphisms(graph)))==3
    return n,len(rows)

def sparse_bound():
    n = 4
    arcs = [(u,v) for u in range(n) for v in range(n) if u!=v]
    bad_masks = [sum(1 << j for j,(u,v) in enumerate(arcs) if (h[v]-h[u])%3==2)
                 for t in product(range(3),repeat=n-1) for h in [(0,)+t]]
    partitions = [p for p in product(range(n),repeat=n)
                  if p[0]==0 and all(p[j]<=1+max(p[:j]) for j in range(1,n))]
    cuts = [(max(p),sum(1 << j for j,(u,v) in enumerate(arcs) if p[u]!=p[v])) for p in partitions]
    colorful = [sum(1 << j for j,(u,v) in enumerate(arcs) if h[u]!=h[v])
                for t in product(range(3),repeat=n-1) for h in [(0,)+t]]
    rigid = 0
    for edges in range(1 << len(arcs)):
        count = sum(not (edges & mask) for mask in bad_masks)
        if count==1:
            rigid += 1
            assert any(all((edges & col & cut).bit_count() >= 2*dim for dim,cut in cuts)
                       for col in colorful)
        for dim,cut in cuts:
            deficit = 2*dim-(edges & cut).bit_count()
            if deficit > 0:
                assert count >= 3**(deficit//2)*2**(deficit%2)
    return 1 << len(arcs),len(partitions),rigid


def equality_ports():
    graph = Digraph()
    ports = [graph.vertex() for _ in range(2)]
    sub = [graph.vertex() for _ in range(5)]
    graph.arcs.update((sub[x],sub[(x+d)%5]) for x in range(5) for d in (1,2))
    p,q = ports
    u,v = sub[:2]
    graph.arcs.update(((u,p),(p,v),(v,q),(q,u)))
    assert not any((v,u) in graph.arcs for u,v in graph.arcs)
    outdeg = Counter(u for u,v in graph.arcs)
    assert outdeg == Counter(v for u,v in graph.arcs) and all(outdeg[x]==1 for x in ports)
    assert max(outdeg.values())==3
    assert set(homomorphisms(graph))=={(c,)*7 for c in range(3)}
    # A sharp degree-two, two-unit-port control. Two removable arcs of T5
    # are replaced by length-two paths; their six endpoints include two ports.
    graph = Digraph()
    v = [graph.vertex() for _ in range(7)]
    graph.arcs = {(x,(x+d)%5) for x in range(5) for d in (1,2)}
    graph.arcs -= {(0,1),(2,3)}
    graph.arcs.update(((0,5),(5,1),(2,6),(6,3)))
    assert set(homomorphisms(graph))=={(c,)*7 for c in range(3)}
    assert [sum(x==i for x,y in graph.arcs) for i in v] == [2,2,2,2,2,1,1]
    return 2


if __name__=='__main__':
    print('sparse power homomorphism counts:',bare_powers())
    print('complete unique-extension tables:',tables(), 'integral marginal tests:',marginals())
    print('AND compiler digraph and physical cubic row counts:',physical_control())
    print('digraph/partition sparsity controls:',sparse_bound(), 'oriented equality controls:',equality_ports())
