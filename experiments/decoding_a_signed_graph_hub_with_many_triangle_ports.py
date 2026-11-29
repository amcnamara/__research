"""Exact signed edge prices for triangle traces of binary Hamming-distance decoders."""

from dataclasses import dataclass
from fractions import Fraction

import networkx as nx

from cographic_energy import shortest_paths
from signed_cut_decoding_when_original_rows_are_graphic import signed_graph_word,tree_signs


EVEN = (0,3,5,6)


def cycle_with_pins(edges,targets,pins,weights=None):
    """Minimize weighted errors over even subgraphs, with specified edge bits."""
    weights = [1]*len(edges) if weights is None else weights
    labels = sorted({v for e in edges for v in e})
    vertex = {v:i for i,v in enumerate(labels)}
    adj = [[] for _ in labels]
    choice,odd = 0,0
    for e,((u,v),bit,w) in enumerate(zip(edges,targets,weights)):
        u,v = vertex[u],vertex[v]
        if w<0 or bit not in (0,1):
            raise ValueError("invalid signed edge cost")
        active = pins.get(e,bit)
        if active:
            choice |= 1 << e
            odd ^= (1 << u) ^ (1 << v)
        if e not in pins and u!=v:
            adj[u].append((v,e,w))
            adj[v].append((u,e,w))
    terminals = [v for v in range(len(labels)) if odd >> v & 1]
    metric = nx.Graph()
    metric.add_nodes_from(terminals)
    for j,u in enumerate(terminals):
        dist,paths = shortest_paths(adj,u)
        for v in terminals[j+1:]:
            if v in dist:
                metric.add_edge(u,v,weight=dist[v],path=paths[v])
    matching = nx.min_weight_matching(metric)
    if 2*len(matching)!=len(terminals):
        return None
    for u,v in matching:
        choice ^= metric[u][v]["path"]
    cost = sum(w for e,(bit,w) in enumerate(zip(targets,weights)) if (choice>>e & 1)!=bit)
    return cost,choice


def trace_prices(ports,table):
    """Return four times an intercept and signed edge weights on the true trace space."""
    if ports==1:
        x,y = table[0],table[1]
        return 4*min(x,y),[(int(y<x),4*abs(y-x))]
    if ports!=3 or set(table)!=set(EVEN):
        raise ValueError("expected a one-bit or an even-triangle table")
    values = [sum(f*(1-2*((t>>j)&1)) for t,f in table.items()) for j in range(3)]
    intercept = sum(table.values())-sum(map(abs,values))
    if intercept<0:
        raise ValueError("the four costs violate their ternary XOR bound")
    return intercept,[(int(c>0),2*abs(c)) for c in values]


@dataclass
class Leaf:
    """The leading edges are virtual and have zero price. Their hub edges have the same order."""
    ports: tuple
    graph: tuple
    target: tuple

    def choices(self):
        k = len(self.ports)
        modes = (0,1) if k==1 else EVEN
        data = {}
        for mode in modes:
            fixed = {e:(mode >> e & 1) for e in range(k)}
            solved = cycle_with_pins(self.graph,[0]*k+list(self.target),fixed,[0]*k+[1]*len(self.target))
            if solved is None:
                raise ValueError("the declared leaf does not realize all interface modes")
            cost,word = solved
            data[mode] = cost,word >> k
        return data


def edge_bit(z,edge):
    u,v = edge
    return z[u]^z[v]


def decode_hub(owned,leaves,*,normalizer=None):
    """Return the physical parity disagreements and the full owned output in source order."""
    size = len(owned)+sum(len(leaf.target) for leaf in leaves)
    s = size if normalizer is None else normalizer
    if not size or s<size:
        raise ValueError("the normalization must cover all priced labels")
    priced = [(edge,b,4) for edge,b in owned]
    tables = []
    intercept = 0
    for leaf in leaves:
        table = leaf.choices()
        base,terms = trace_prices(len(leaf.ports),{t:x[0] for t,x in table.items()})
        intercept += base
        priced.extend((e,b,w) for e,(b,w) in zip(leaf.ports,terms))
        tables.append(table)
    # Reading one value for every hub site also resolves zero-price edges and isolated interfaces.
    baseline = tree_signs([e for e,b,w in priced],[b for e,b,w in priced])
    def complete(z):
        word = [edge_bit(z,e) for e,b in owned]
        cost = sum(x!=b for x,(e,b) in zip(word,owned))
        for leaf,table in zip(leaves,tables):
            trace = sum(edge_bit(z,e) << i for i,e in enumerate(leaf.ports))
            value,bits = table[trace]
            cost += value
            word.extend((bits>>j)&1 for j in range(len(leaf.target)))
        check = intercept+sum(w for e,b,w in priced if edge_bit(z,e)!=b)
        if check!=4*cost:
            raise ArithmeticError("the edge prices failed their conditional cost identity")
        return cost,tuple(word)
    first = complete(baseline)
    if 32*first[0]<3*s:
        return first
    if owned:
        physical = tree_signs([e for e,b in owned],[b for e,b in owned])
        first = min(first,complete(baseline | physical))
        if 32*first[0]<3*s:
            return first
    edges,targets = [],[]
    for e,b,w in priced:
        if e[0]!=e[1]:
            edges.extend([e]*w)
            targets.extend([b]*w)
    dummy = 1+max(baseline)
    padding = 8*s-len(edges)
    if padding:
        edges.extend([(dummy,dummy+1)]*padding)
        targets.extend([0]*padding)
    bits,_ = signed_graph_word(edges,targets,deterministic=True,early_fraction=Fraction(1,24))
    return min(first,complete({v:bits.get(v,0) for v in baseline}))
