"""Uniform hard-core counting at oriented degree two via one constant-TV silent marker.

The explicit oracle queries are polynomial, with large powers. Store them as
copy instructions for exact tests. Expand only in the actual reduction.
"""
from dataclasses import dataclass
from fractions import Fraction as Q

import networkx as nx

from outdegree_two_conflicts_on_reciprocal_prism_cells import compile_contacts,orientation

BIAS = Q(10**20,9**21)


def high(other):
    if other is None:
        return Q(1)
    if not isinstance(other,int) or other<1:
        raise ValueError("expected a positive neighbor cap")
    return Q(1<<other,(1<<other)+2)


def radius(other):
    return (high(other)-Q(1,3))/2


def odds_tree(target):
    """A tree oriented to vertex 0 implementing the requested occupied/vacant odds."""
    t = Q(target)
    if not 0<t<=1:
        raise ValueError("target odds must be in (0,1]")
    graph = nx.DiGraph()
    graph.add_node(0)
    parent = 0
    while t!=1:
        while t<=Q(1,2):
            graph.add_edge(len(graph),parent)
            t *= 2
        if t==1:
            break
        child = len(graph)
        graph.add_edge(child,parent)
        parent = child
        t = 1/t-1
    return graph


def levels(tolerance):
    if not 0<tolerance<1:
        raise ValueError("positive comparison slack required")
    gap,depth = Q(tolerance)/14,0
    while gap<Q(1,200):
        depth += 2
        gap *= Q(9,4)
    return depth+6


def append_copies(graph,parent,block,root,k):
    """Edges point from the copied child roots to the parent. Relabel once per copy."""
    for _ in range(k):
        start = len(graph)
        new = {v:start+i for i,v in enumerate(block)}
        graph.add_nodes_from(new.values())
        graph.add_edges_from((new[u],new[v]) for u,v in block.edges())
        graph.add_edge(new[root],parent)


@dataclass
class Probe:
    graph: nx.DiGraph
    root: int
    pivot: Q
    slack: Q
    margin: Q
    other: int | None = None

    def __post_init__(self):
        if not 0<self.margin<=radius(self.other) or not 0<=self.pivot<=Q(1,2):
            raise ValueError("invalid error margin or threshold")
        if self.graph.out_degree(self.root)>=2 or any(d>2 for _,d in self.graph.out_degree):
            raise ValueError("the first attachment needs one free outgoing slot")
        self.bias = 1/(9*(1-Q(self.pivot)))
        self.depth = levels(self.slack)
        j,delta = 1,self.margin/(self.other or 1)
        while Q(18,25)**j>delta/16 or (2*Q(199,200)**2)**j<32/delta:
            j += 1
        self.batch = j

    def size(self):
        n = len(self.graph)+len(odds_tree(self.bias))
        height = len(odds_tree(BIAS))
        for _ in range(self.depth):
            n = 20*n+height
        bank = (1<<self.batch)*(1+2*self.batch*n)
        if self.other is not None:
            bank = self.other*(1+bank)
        return 2+2*bank

    def expand(self,*,cap=None):
        """Produce the ordinary finite graph. A diagnostic cap is optional."""
        if cap is not None and self.size()>cap:
            raise ValueError("use the compressed instruction for this size")
        graph = odds_tree(self.bias)
        append_copies(graph,0,self.graph,self.root,1)
        for _ in range(self.depth):
            block = odds_tree(BIAS)
            append_copies(block,0,graph,0,20)
            graph = block
        bundle = odds_tree(1)
        append_copies(bundle,0,graph,0,2*self.batch)
        degree = 1<<self.batch
        if self.other is not None:
            top = odds_tree(1)
            append_copies(top,0,bundle,0,degree)
            bundle,degree = top,self.other
        result = nx.DiGraph([(0,1)])
        for v in (0,1):
            append_copies(result,v,bundle,0,degree)
        assert len(result)==self.size() and max(dict(result.out_degree()).values())<=2
        return result

    def program(self):
        return compile_contacts(self.expand(),(0,1),inverted=True)[1].program


def compare_by_samples(sample,probe,failure):
    """sample(program) must generate a fresh XOR for its compiled ordinary input."""
    if not 0<failure<1:
        raise ValueError("expected a failure bound in (0,1)")
    steps = (1//failure+1).bit_length()
    n = int(2*steps//probe.margin**2)+1
    program = probe.program()
    vacancy = sum(1-sample(program) for _ in range(n))
    if probe.other is not None:
        return vacancy < n*(high(probe.other)+Q(1,3))/2
    return 3*vacancy>=2*n


def exposed(graph,v,slack,margin,compare,other=None):
    """A fresh root estimate needs only the connected component of the marked vertex."""
    component = graph.subgraph(nx.node_connected_component(graph.to_undirected(as_view=True),v)).copy()
    low,high = Q(0),Q(1,2)
    while high-low>slack:
        pivot = (low+high)/2
        if compare(Probe(component,v,pivot,slack,margin,other)):
            low = pivot
        else:
            high = pivot
    return (low+high)/2


def partition(digraph,epsilon,margin,compare,other=None):
    """Estimate the partition by peeling one sink or opening one directed cycle."""
    if not 0<epsilon<1:
        raise ValueError("expected relative accuracy in (0,1)")
    if not digraph.is_directed() or digraph.is_multigraph() or nx.number_of_selfloops(digraph):
        raise ValueError("expected a simple oriented graph")
    if any(d>2 for _,d in digraph.out_degree) or any(digraph.has_edge(v,u) for u,v in digraph.edges()):
        raise ValueError("expected an orientation with outdegree at most two")
    graph = digraph.copy()
    value = Q(1)
    slack = Q(epsilon)/(256*max(1,len(graph)))
    def p(g,v):
        return exposed(g,v,slack,margin,compare,other)
    while graph:
        sinks = [x for x,k in graph.out_degree if k==0]
        if sinks:
            v = sinks[0]
            value /= 1-p(graph,v)
            graph.remove_node(v)
            continue
        cycle = nx.find_cycle(graph)
        u,v = cycle[0]
        graph.remove_edge(u,v)
        changed = graph.copy()
        changed.remove_edges_from(cycle[1:])
        changed.add_edges_from((b,a) for a,b in cycle[1:])
        without = changed.copy()
        without.remove_node(u)
        joint = p(changed,v)-(1-p(graph,u))*p(without,v)
        value *= 1-min(Q(1,4),max(Q(0),joint))
    return value


def relative_count(graph,epsilon,margin,confidence_error,sample,other=None):
    """Randomized reduction. Materializes exponentially large-in-depth finite trees."""
    if not 0<confidence_error<1 or not 0<margin<=radius(other) or not 0<epsilon<1:
        raise ValueError("invalid accuracy")
    n = max(1,len(graph))
    max_queries = 9*n*(1+int(256*n//Q(epsilon)).bit_length())
    def compare(probe):
        return compare_by_samples(sample,probe,Q(confidence_error)/max_queries)
    return partition(orientation(graph),epsilon,margin,compare,other)
