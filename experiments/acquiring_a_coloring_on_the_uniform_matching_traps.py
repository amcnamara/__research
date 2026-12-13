"""Complete the uniform matching comparison at the level of the recovered graph."""
from random import Random
import networkx as nx
from check_trapped_matchings_at_the_coupled_marker import EDGES, PORTS, N
from deciding_the_coupled_marker_on_recognized_cubic_reductions import Marker,Outside
from recovering_a_coupled_flow_through_petersen_six_terminals import cubic
from simultaneous_six_cycle_corrections_for_the_coupled_prism_marker import extend,valid


def short(g,bound=8):
    """Union of edges in simple cycles of length at most bound in a cubic graph."""
    touched = nx.Graph()
    for u in g:
        partial = [(u,)]
        while partial:
            p = partial.pop()
            if len(p)>=3 and u in g[p[-1]]:
                nx.add_cycle(touched,p)
            if len(p)<bound:
                partial.extend(p+(v,) for v in g[p[-1]] if v>u and v not in p)
    return touched


def acquire(g):
    if not cubic(g):
        raise Outside("expected a connected simple cubic input")
    model = nx.Graph(EDGES)
    groups = short(g)
    factor = nx.Graph()
    seen = set()
    for core in nx.connected_components(groups):
        if len(core)!=N-1:
            raise Outside("wrong size of short-cycle component")
        boundary = {v for x in core for v in g[x] if v not in core}
        extra = {v for v in boundary if len(set(g[v])&core)>=2}
        part = core|extra
        if len(part)!=N or not part.isdisjoint(seen):
            raise Outside("no unique missing vertex")
        inside = g.subgraph(part)
        where = nx.vf2pp_isomorphism(model,inside)
        if where is None:
            raise Outside("wrong interior chords")
        seen.update(part)
        nx.add_cycle(factor,[where[i] for i in range(N)])
    if seen!=set(g):
        raise Outside("uncovered vertex")
    result = extend(g,factor)
    if not valid(g,result):
        raise ArithmeticError("incorrect restoration")
    return result


class BlockMarker(Marker):
    def __init__(self,guard):
        self.guard = guard
        self.unit = guard.unit
        self.colors = acquire(guard.graph)


def source(m,seed):
    rng = Random(seed)
    # Three edge-disjoint Hamilton circuits for prime m>=7.
    g = nx.Graph()
    free = {}
    for i in range(m):
        g.add_edges_from((i*N+x,i*N+y) for x,y in EDGES)
        free[i] = list(PORTS)
        rng.shuffle(free[i])
    for i in range(m):
        for d in (1,2,3):
            j = (i+d)%m
            g.add_edge(i*N+free[i].pop(),j*N+free[j].pop())
    names = list(g)
    rng.shuffle(names)
    return nx.relabel_nodes(g,dict(enumerate(names)))


if __name__=="__main__":
    block = nx.Graph(EDGES)
    inside = short(block)
    missing = set(block)-set(inside)
    assert nx.is_connected(inside) and (len(inside),inside.number_of_edges())==(43,60)
    print("missing original vertex",missing)
    for m in (7,11,19,31,67):
        g = source(m,890170+m)
        assert valid(g,acquire(g))
        print("m, n, portals",m,len(g),6*m)
    try:
        acquire(nx.petersen_graph())
    except Outside:
        pass
    else:
        raise AssertionError("unrecognized input was accepted")
