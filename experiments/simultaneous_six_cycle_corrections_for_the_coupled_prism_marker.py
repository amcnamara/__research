"""Recover a two-factor with disjoint alternating hexagons from an unmarked cubic graph."""
import networkx as nx


def edge(u,v):
    return (u,v) if u<v else (v,u)


def valid(g,t):
    return (t is not None and set(t)=={edge(*e) for e in g.edges}
            and all(len(g[u])==3 and {t[edge(u,v)] for v in g[u]}=={1,2,3} for u in g))


def rotor(s):
    """A growing test. None of these ordering choices go into recover()."""
    if s<4 or s%2:
        raise ValueError("even side at least four")
    m = s*s
    g = nx.cycle_graph(m)
    h = nx.Graph()
    for a in range(m):
        i,j = divmod(a,s)
        h.add_edge(a,i*s+(j+1)%s)
        h.add_edge(a,(a+s)%m)
    port = {}
    for a in range(m):
        t = m+5*a
        nx.add_cycle(g,range(t,t+5))
        g.add_edge(a,t)
        pair = a^1
        for k,b in enumerate([pair]+sorted(set(h[a])-{pair}),1):
            port[a,b] = t+k
    g.add_edges_from((port[a,b],port[b,a]) for a,b in h.edges)
    return g


def pentagons(g):
    """Canonical rotations and reversals of all cycles of length five."""
    for a in g:
        stack = [(a,)]
        while stack:
            p = stack.pop()
            if len(p)==5:
                if a in g[p[-1]] and p[1]<p[-1]:
                    yield p
                continue
            stack.extend(p+(x,) for x in g[p[-1]] if x>a and x not in p)


def walk(g):
    """Order one cycle in a 2-regular simple graph."""
    v = min(g)
    p = [v,min(g[v])]
    while True:
        nxt, = (w for w in g[p[-1]] if w!=p[-2])
        if nxt==v:
            return p
        p.append(nxt)


def extend(g,factor):
    """The complement uses color 3. Alternate 1 and 2 on every even circuit."""
    if set(factor)!=set(g) or any(d!=2 for _,d in factor.degree()):
        raise ValueError("expected a spanning collection of cycles")
    t = {edge(u,v):3 for u,v in g.edges if not factor.has_edge(u,v)}
    for side in nx.connected_components(factor):
        if len(side)%2:
            return None
        p = walk(factor.subgraph(side))
        for j,v in enumerate(p):
            t[edge(p[j-1],v)] = 1+j%2
    assert valid(g,t)
    return t


def switches(g):
    """Return the received two-factor and moves as (deleted, inserted) edge lists."""
    if (not g or g.is_multigraph() or g.is_directed() or nx.number_of_selfloops(g)
            or any(d!=3 for _,d in g.degree())):
        return None
    rims = list(pentagons(g))
    owner = {x:j for j,c in enumerate(rims) for x in c}
    if len(owner)!=5*len(rims):
        return None
    rest = set(g)-set(owner)
    if not rest or len(rest)%2 or len(rest)!=len(rims):
        return None
    ring = g.subgraph(rest)
    if any(d!=2 for _,d in ring.degree()) or not nx.is_connected(ring):
        return None
    p = walk(ring)
    tip = {u:next(x for x in g[u] if x in owner) for u in p}
    if len({owner[x] for x in tip.values()})!=len(rims):
        return None
    f = nx.Graph(ring)
    for c in rims:
        nx.add_cycle(f,c)
    for shift in (0,1):
        ops = []
        for j in range(shift,len(p),2):
            u,v = p[j],p[(j+1)%len(p)]
            a,b = tip[u],tip[v]
            choice = next(((x,y) for x in sorted(f[a]) for y in sorted(f[b])
                           if g.has_edge(x,y)),None)
            if choice is None:
                break
            x,y = choice
            ops.append((((u,v),(a,x),(b,y)), ((u,a),(x,y),(b,v))))
        else:
            return f,tuple(ops)
    return None


def recover(graph):
    """Declining to find a switch family is not an infeasibility certificate."""
    result = switches(graph)
    if result is None:
        return None
    f,ops = result
    assert extend(graph,f) is None
    for delete,insert in ops:
        f.remove_edges_from(delete)
        f.add_edges_from(insert)
    assert nx.is_connected(f)
    return extend(graph,f)
