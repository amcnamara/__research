"""Invert a cubic superposition with unmarked Petersen six-terminal blocks."""

from itertools import combinations, permutations, product
import networkx as nx
from simultaneous_six_cycle_corrections_for_the_coupled_prism_marker import edge, pentagons, valid

COLORS = (1,2,3)
NAMES = (1,3,4,5,6,7,8,9)
INSIDE = ((1,6),(3,4),(3,8),(4,9),(5,7),(5,8),(6,8),(6,9),(7,9))


def hull(base):
    """Forward control only. Input names need not be consecutive."""
    require(cubic(base))
    g = nx.convert_node_labels_to_integers(base,ordering="sorted")
    b = g.copy()
    g.remove_edges_from(list(g.edges()))
    ports = {}
    for j,(u,v) in enumerate(sorted(edge(*e) for e in b.edges)):
        p = dict(zip(NAMES,range(len(b)+8*j,len(b)+8*j+8)))
        g.add_edges_from((p[i],p[k]) for i,k in INSIDE)
        g.add_edges_from(((u,p[1]),(v,p[1])))
        for x,y,i,k in ((u,v,4,5),(v,u,3,7)):
            a,c = sorted(set(b[x])-{y})
            ports[x,y,a], ports[x,y,c] = p[i],p[k]
    for x in b:
        g.add_edges_from((ports[x,u,v],ports[x,v,u]) for u,v in combinations(b[x],2))
    assert cubic(g)
    return g


def require(test):
    if not test:
        raise ValueError("unrecognized six-terminal superposition")


def cubic(g):
    return (g and not g.is_multigraph() and not g.is_directed() and not nx.number_of_selfloops(g)
            and all(d==3 for _,d in g.degree()) and nx.is_connected(g))


def one(xs):
    item, = xs
    return item


def internal(a,b,c,d,e,f):
    """Enumerate all interior edge colorings in the order INSIDE."""
    for x,y in product(COLORS,repeat=2):
        h = a^d
        i = e^y
        j = x^y
        k = c^j
        data = (h,i,y,b^i,k,j,x,x^h,k^f)
        if all(data) and not ((b^i)^(k^f)^(x^h)):
            yield data


def sites(through):
    """Enumerate options at a center with transmitted colors in port order."""
    for central in permutations(COLORS):
        agree = tuple(x==y for x,y in zip(central,through))
        d,e,f = [x^y for x,y in zip(central,through)]
        assert not d^e^f
        for c in COLORS:
            if c!=d and c!=e:
                yield agree,central,(c,c^d,c^e)


def orient(g):
    """Return tails at all edges. Any maximal independent set suffices."""
    chosen = set()
    for u in sorted(g):
        if chosen.isdisjoint(g[u]):
            chosen.add(u)
    tails = {edge(u,v):u for u in chosen for v in g[u]}
    h = g.subgraph(set(g)-chosen)
    for part in nx.connected_components(h):
        ends = [u for u in part if h.degree(u)<2]
        path = list(nx.dfs_preorder_nodes(h,source=min(ends or part)))
        if not ends:
            path.append(path[0])
        for u,v in zip(path,path[1:]):
            tails[edge(u,v)] = u
    assert len(tails)==g.number_of_edges()
    return tails


class Transfer:
    """Reject on failed recognition. The old edges and the terminal orders are inferred."""

    def __init__(self,g):
        require(cubic(g))
        self.graph = g
        core = nx.Graph()
        for cycle in pentagons(g):
            nx.add_cycle(core,cycle)
        thin = g.subgraph(set(g)-set(core))
        b = nx.Graph()
        b.add_nodes_from(v for v,d in thin.degree if d==3)
        self.base = b
        self.p = {}
        self.w = {}
        # Identify the midpoint 1 by residual degree two in the subdivision.
        for z in nx.connected_components(core):
            require(len(z)==7)
            outside = {v:one(x for x in g[v] if x not in z)
                       for v in z if core.degree(v)==2}
            h = one(x for x in outside.values() if x in thin)
            k = one(v for v in outside if outside[v]==h)
            u,v = sorted(thin[h])
            require(u in b and v in b and not b.has_edge(u,v))
            b.add_edge(u,v)
            self.p[u,v] = {1:h,6:k}
        require(cubic(b) and len(g)==13*len(b))
        owner = {}
        for e,p in self.p.items():
            for v in nx.node_connected_component(core,p[6]):
                owner[v] = e
        # A cross-edge of thetas determines its center as the common old endpoint.
        for (u,v),p in self.p.items():
            i,j = sorted(core[p[6]])
            p[8],p[9] = i,j
            for root,r,s in ((i,5,3),(j,4,7)):
                for x in set(core[root])-{p[6]}:
                    y = one(z for z in g[x] if z not in core[x])
                    require(y in owner)
                    c = one(set(owner[y]) & {u,v})
                    p[r if c==u else s] = x
                    self.w[c,v if c==u else u,one(set(owner[y])-{c})] = x
            require(set(p)==set(NAMES) and len(set(p.values()))==8)
        # Verify every old edge of the input and rule out missing or duplicate ports.
        edges = []
        for (u,v),p in self.p.items():
            edges.extend((p[i],p[j]) for i,j in INSIDE)
            edges.extend(((u,p[1]),(v,p[1])))
        for z in b:
            for x,y in combinations(b[z],2):
                require((z,x,y) in self.w and (z,y,x) in self.w)
                edges.append((self.w[z,x,y],self.w[z,y,x]))
        require(len(edges)==g.number_of_edges() and {edge(*e) for e in edges}=={edge(*e) for e in g.edges})

    def lift(self,colors):
        require(valid(self.base,colors))
        tails = orient(self.base)
        output = {}
        for z in self.base:
            ends = sorted(self.base[z])
            edges = [edge(z,x) for x in ends]
            through = [colors[e] for e in edges]
            agree = tuple(tails[e]==z for e in edges)
            _,centers,links = next(a for a in sites(through) if a[0]==agree)
            for e,c in zip(edges,centers):
                output[edge(z,self.p[e][1])] = c
            for (x,y),c in zip(combinations(ends,2),links):
                output[edge(self.w[z,x,y],self.w[z,y,x])] = c
        for (u,v),p in self.p.items():
            def terminal(i):
                x = one(y for y in self.graph[p[i]] if edge(y,p[i]) in output)
                return output[edge(p[i],x)]
            values = output[edge(p[1],u)],terminal(4),terminal(5),output[edge(p[1],v)],terminal(3),terminal(7)
            data = one(internal(*values))
            for (x,y),c in zip(INSIDE,data):
                output[edge(p[x],p[y])] = c
        assert valid(self.graph,output)
        return output

    def contract(self,colors):
        require(valid(self.graph,colors))
        base = {}
        for (u,v),p in self.p.items():
            root = colors[edge(p[1],u)]
            for z in (4,5):
                x = one(y for y in self.graph[p[z]] if y not in p.values())
                root ^= colors[edge(x,p[z])]
            base[u,v] = root
        assert valid(self.base,base)
        return base
