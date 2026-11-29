"""Face-parity extensions and separated compulsory edges in genuine plane cubic hosts."""

from collections import deque
from itertools import product

import networkx as nx

from regular_completions_on_half_clique_permissions import factor_cycles, normalized


def edge(a,b):
    return (a,b) if a < b else (b,a)


def binary_components(n, edges):
    """Return the signed bipartition and component indices, or an odd-walk obstruction."""
    adjacency = [[] for _ in range(n)]
    for a,b in edges:
        adjacency[a].append(b)
        adjacency[b].append(a)
    signs, components = [-1]*n, [-1]*n
    count = 0
    for v in range(n):
        if signs[v] >= 0:
            continue
        signs[v], components[v] = 0,count
        queued = deque([v])
        while queued:
            a = queued.popleft()
            for b in adjacency[a]:
                if signs[b] < 0:
                    signs[b], components[b] = signs[a]^1,count
                    queued.append(b)
                elif signs[b] == signs[a]:
                    return None
        count += 1
    return signs, components, count


class PlanePins:
    def __init__(self, graph):
        if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
                or set(graph) != set(range(len(graph))) or not nx.is_connected(graph)
                or any(d != 3 for _,d in graph.degree())):
            raise ValueError("expected a connected simple cubic graph numbered from zero")
        planar, embedding = nx.check_planarity(graph)
        if not planar:
            raise ValueError("expected a planar graph")
        self.graph = graph
        faces, owner, seen = [], {}, set()
        for a,b in embedding.edges():
            if (a,b) in seen:
                continue
            walk = embedding.traverse_face(a,b,seen)
            for u,v in zip(walk,walk[1:]+walk[:1]):
                owner[u,v] = len(faces)
            faces.append(tuple(walk))
        self.faces = tuple(faces)
        self.dual = {edge(a,b):(owner[a,b],owner[b,a]) for a,b in graph.edges()}
        self.odd = frozenset(k for k,r in enumerate(faces) if len(r)%2)

    def legal(self, pins):
        pins = normalized(pins)
        if not pins <= self.dual.keys():
            raise ValueError("prescribed edge outside the possible-missing graph")
        allowed = self.graph.copy()
        allowed.remove_edges_from(pins)
        matching = normalized(nx.max_weight_matching(allowed,maxcardinality=True,weight=None))
        return frozenset(self.dual)-matching if 2*len(matching) == len(self.graph) else None

    def decode_faces(self, colors, pins=()):
        color_edge = {e:colors[a]^colors[b] for e,(a,b) in self.dual.items()}
        if (any(c not in (1,2,3) for c in color_edge.values())
                or any(color_edge[e] == 1 for e in pins)):
            raise ValueError("invalid face colors for the prescribed completion")
        result = frozenset(e for e,c in color_edge.items() if c != 1)
        rings = factor_cycles(len(self.graph),result)
        assert all(len(r)%2 == 0 for r in rings)
        return result, {v for ring in rings for v in ring[::2]}

    def solve(self, pins):
        """Enumerate only the independent component flips left by the forced dual edges."""
        pins = normalized(pins)
        if not pins <= self.dual.keys():
            raise ValueError("prescribed edge outside the possible-missing graph")
        compiled = binary_components(len(self.faces),[self.dual[e] for e in pins])
        if compiled is None or any(a==b for a,b in self.dual.values()):
            return None
        start, names, count = compiled
        for tail in product((0,1),repeat=count-1):
            flips = (0,*tail)
            coarse = [s^flips[k] for s,k in zip(start,names)]
            residual = [(a,b) for a,b in self.dual.values() if coarse[a]==coarse[b]]
            fine = binary_components(len(self.faces),residual)
            if fine is not None:
                colors = [2*a+b for a,b in zip(coarse,fine[0])]
                factor, half = self.decode_faces(colors,pins)
                return colors,factor,half
        return None

    def vertex_solve(self, pins):
        """Complete the monochromatic edges to a matching after choosing vertex polarities."""
        pins = normalized(pins)
        if not pins <= self.dual.keys():
            raise ValueError("prescribed edge outside the possible-missing graph")
        compiled = binary_components(len(self.graph),pins)
        if compiled is None:
            return None
        start, names, count = compiled
        for tail in product((0,1),repeat=count-1):
            flips = (0,*tail)
            spin = [s^flips[k] for s,k in zip(start,names)]
            fixed = {e for e in self.dual if spin[e[0]] == spin[e[1]]}
            covered = {v for e in fixed for v in e}
            if len(covered) != 2*len(fixed):
                continue
            rest = self.graph.copy()
            rest.remove_nodes_from(covered)
            rest.remove_edges_from(pins)
            top = {v for v in rest if not spin[v]}
            mate = nx.bipartite.maximum_matching(rest,top_nodes=top)
            if len(mate) == len(rest):
                matching = fixed | normalized(mate.items())
                half = {v for v in self.graph if spin[v]}
                return frozenset(self.dual.keys()-matching),half
        return None

    def charge_certificate(self, factor):
        """Extract the equal-spin subset of its complementary matching from dual trees."""
        factor = normalized(factor)
        if not factor <= self.dual.keys():
            raise ValueError("factor outside the possible-missing graph")
        factor_cycles(len(self.graph),factor)
        matching = self.dual.keys()-factor
        edges = [[] for _ in self.faces]
        for e in matching:
            a,b = self.dual[e]
            edges[a].append((b,e))
            edges[b].append((a,e))
        seen = set()
        correction = set()
        for root in range(len(self.faces)):
            if root in seen:
                continue
            tree = [(root,None,None)]
            seen.add(root)
            charge = {root:root in self.odd}
            for a,_,_ in tree:
                for b,e in edges[a]:
                    if b not in seen:
                        seen.add(b)
                        tree.append((b,a,e))
                        charge[b] = b in self.odd
            for b,a,e in reversed(tree[1:]):
                if charge[b]:
                    correction.add(e)
                    charge[a] ^= True
            if charge[root]:
                return None
        return frozenset(correction)


def inflate(graph, reference):
    """Replace every vertex by a triangle; retain the named edge and matching witnesses."""
    if not set(reference) <= normalized(graph.edges):
        raise ValueError("reference edge outside the graph")
    ports = {}
    changed = nx.Graph()
    match = set()
    for v in graph:
        ns = sorted(graph[v])
        values = tuple(3*v+i for i in range(3))
        ports.update({(v,w):i for w,i in zip(ns,values)})
        changed.add_edges_from(zip(values,values[1:]+values[:1]))
        rest = tuple(ports[v,w] for w in ns if edge(v,w) not in reference)
        if len(rest) != 2:
            raise ValueError("reference is not a perfect matching")
        match.add(edge(*rest))
    old = {edge(v,w):edge(ports[v,w],ports[w,v]) for v,w in graph.edges()}
    changed.add_edges_from(old.values())
    match.update(old[e] for e in reference)
    return changed, frozenset(match), old


def separated_prisms(depth):
    graph = nx.circular_ladder_graph(3)
    reference = normalized((i,i+3) for i in range(3))
    yes = normalized(((0,1),(1,2),(3,4)))
    no = normalized(((0,1),(1,2),(0,2)))
    for _ in range(depth):
        graph,reference,old = inflate(graph,reference)
        yes = frozenset(old[e] for e in yes)
        no = frozenset(old[e] for e in no)
    return graph,reference,yes,no


def fold_triangles(graph, pins):
    """Transport forbidden colors through contractible triangles and reconstruct a word."""
    current = graph.copy()
    active = set(normalized(pins))
    history = []
    while len(current) > 4:
        found = None
        for a in current:
            for b in current[a]:
                for c in current[a].keys() & current[b].keys():
                    triangle = (a,b,c)
                    outside = [next(x for x in current[v] if x not in triangle) for v in triangle]
                    if len(set(outside)) == 3:
                        found = triangle,outside
                        break
                if found:
                    break
            if found:
                break
        if found is None:
            break
        tri, outside = found
        center = max(current)+1
        lifts = {}
        for i,w in enumerate(outside):
            new = edge(center,w)
            preimages = (edge(tri[i],w),edge(tri[(i+1)%3],tri[(i+2)%3]))
            lifts[new] = preimages
            if active.intersection(preimages):
                active.difference_update(preimages)
                active.add(new)
        current.remove_nodes_from(tri)
        current.add_edges_from(lifts)
        history.append(lifts)
    ids = {v:i for i,v in enumerate(current)}
    core = nx.relabel_nodes(current,ids)
    solver = PlanePins(core)
    answer = solver.solve(edge(ids[a],ids[b]) for a,b in active)
    if answer is None:
        return len(current),None
    faces = answer[0]
    colors = {}
    for a,b in current.edges():
        i,j = solver.dual[edge(ids[a],ids[b])]
        colors[edge(a,b)] = faces[i]^faces[j]
    for lifts in reversed(history):
        for e,old in lifts.items():
            color = colors.pop(e)
            colors.update({f:color for f in old})
    factor = frozenset(e for e,c in colors.items() if c != 1)
    rings = factor_cycles(len(graph),factor)
    assert all(len(r)%2 == 0 for r in rings)
    return len(current),(colors,factor,{v for r in rings for v in r[::2]})


def prism_necklace(count):
    if count < 2:
        raise ValueError("expected at least two prism cells")
    graph = nx.Graph()
    pins,reference = set(),set()
    prism = nx.circular_ladder_graph(3)
    prism.remove_edge(0,1)
    for j in range(count):
        base = 6*j
        graph.add_edges_from((base+a,base+b) for a,b in prism.edges)
        connector = edge(base+1,6*((j+1)%count))
        graph.add_edge(*connector)
        pins.update((connector,(base+4,base+5)))
        reference.update((base+i,base+i+3) for i in range(3))
    return graph,frozenset(pins),frozenset(reference)
