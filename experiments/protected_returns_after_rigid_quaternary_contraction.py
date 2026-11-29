"""Fair-tree floors after averaging all orientations of a rigid spanning forest."""

from fractions import Fraction as F
from itertools import combinations

from bond_port_support_on_closed_additions import SupportedRootLaw, rigid_port_factors
from return_support_on_two_quaternary_cycles import crossed_weight
from root_support_on_mixed_quaternary_additions import ClosedQuaternaryLaw, quotient, suppress_regions


def projected_weights(charges,edges):
    pieces,_,_ = rigid_port_factors(charges,edges)
    owner = {v:r for r,sites in pieces.items() for v in sites}
    links = {}
    loops = []
    for (u,v),matrix in edges.items():
        weight = crossed_weight(matrix)
        if not weight:
            continue
        a,b = sorted((owner[u],owner[v]))
        if a==b:
            loops.append(weight)
        else:
            links[a,b] = max(links.get((a,b),F(0)),weight)
    return tuple(pieces),links,sorted(loops,reverse=True)


def graph_on(vertices,links):
    adj = {v:set() for v in vertices}
    for u,v in links:
        if u in adj and v in adj:
            adj[u].add(v)
            adj[v].add(u)
    return adj


def core_components(adj,degree):
    neighbors = {v:set(ns) for v,ns in adj.items()}
    todo = [v for v,ns in neighbors.items() if len(ns)<degree]
    for v in todo:
        for u in neighbors.pop(v):
            neighbors[u].remove(v)
            if len(neighbors[u])==degree-1:
                todo.append(u)
    remaining = set(neighbors)
    result = []
    while remaining:
        block = [remaining.pop()]
        for v in block:
            found = neighbors[v] & remaining
            remaining -= found
            block.extend(found)
        result.append(frozenset(block))
    return result


def shortest_cycle(adj):
    """Find a shortest simple cycle by removing an edge and using a shortest path."""
    best = None
    for u in adj:
        for v in adj[u]:
            if u>=v:
                continue
            parent = {u:None}
            queue = [u]
            for a in queue:
                for b in adj[a]:
                    if (a,b)==(u,v) or b in parent:
                        continue
                    parent[b] = a
                    queue.append(b)
                if v in parent:
                    break
            if v in parent:
                cycle = [v]
                while cycle[-1]!=u:
                    cycle.append(parent[cycle[-1]])
                if best is None or len(cycle)<len(best):
                    best = tuple(cycle)
                if len(best)==3:
                    return best
    return best


def cotree_pair(adj):
    """Force disjoint complete stars into a spanning tree, then pack cycles in its complement."""
    taken = set()
    forced = []
    for v in sorted(adj,key=lambda x:(len(adj[x]),x)):
        star = adj[v]|{v}
        if taken.isdisjoint(star):
            forced.extend(tuple(sorted((u,v))) for u in adj[v])
            taken.update(star)
    edges = sorted((u,v) for u in adj for v in adj[u] if u<v)
    parent = {v:v for v in adj}

    def root(v):
        while parent[v]!=v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    tree = set()
    for u,v in forced+edges:
        a,b = root(u),root(v)
        if a!=b:
            parent[a] = b
            tree.add((u,v))
    if len(tree)!=len(adj)-1:
        raise ValueError("the protected region must be connected")
    cotree = graph_on(adj,set(edges)-tree)
    first = shortest_cycle(cotree)
    if first:
        other = set(cotree)-set(first)
        second = shortest_cycle({v:cotree[v]&other for v in other})
        if second:
            return first,second
    return None


def region_floor(vertices,links):
    adj = graph_on(vertices,links)
    local = {(u,v):links[u,v] for u in adj for v in adj[u] if u<v}
    if not local:
        return F(0),None
    minimum = min(local.values())
    if len(adj)>=8 and all(len(adj[u])+len(adj[v])>=10 for u,v in combinations(adj,2) if v not in adj[u]):
        return minimum**2/32,"Ore degree ten"
    if len(adj)<=7 and min(map(len,adj.values()))>=3:
        # With all these boundedly many links crossed the protected-core bound exceeds 1/64.
        weight = F(1)
        for b in local.values():
            weight *= b
        return weight/64,"small crossed core"
    pair = cotree_pair(adj)
    if pair is None:
        return F(0),None
    weights = [max(local[tuple(sorted((v,cycle[i-1])))] for i,v in enumerate(cycle)) for cycle in pair]
    return weights[0]*weights[1]/32,("cotree",pair)


def contracted_floor(charges,edges):
    vertices,links,loops = projected_weights(charges,edges)
    lower = loops[0]*loops[1]/8 if len(loops)>=2 else F(0)
    reason = "two internal crossed chords" if lower else None
    adj = graph_on(vertices,links)
    regions = {frozenset(vertices)}
    for degree in (3,4,5):
        regions.update(core_components(adj,degree))
    for region in sorted(regions,key=lambda s:(len(s),sorted(s))):
        value,kind = region_floor(region,links)
        if value>lower:
            lower,reason = value,kind
    return lower,reason


class ContractedReturnRootLaw(SupportedRootLaw):
    def __init__(self,rows,*,names=None):
        self.law = ClosedQuaternaryLaw(rows,names=names)
        initial = quotient(self.law)
        self.lower,self.reason = max((contracted_floor(*initial),contracted_floor(*suppress_regions(*initial))),
                                     key=lambda result:result[0])
        if not self.lower:
            raise ValueError("no protected return certificate on the rigid component graph")
