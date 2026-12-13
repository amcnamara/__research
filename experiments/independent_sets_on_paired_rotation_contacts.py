"""Two nominations on three reciprocal contacts. The independent-set law is unweighted."""
from collections import Counter
import networkx as nx

from rotation_covers_for_exchanged_latin_prism_colors import recover


class PairedRotations:
    def __init__(self,triples,marker):
        self.triples = tuple(triples)
        self.marker = marker
        self.cells,self.ports = recover(self.triples)
        paths = nx.MultiGraph()
        paths.add_nodes_from(self.ports)
        directions = []
        for cell in self.cells:
            if sorted(len(r.wires) for r in cell)!=[0,1,2]:
                raise ValueError("expected exactly two nominated rotations")
            blank,one,pair = sorted(cell,key=lambda r:len(r.wires))
            u,v = pair.wires
            x, = one.wires
            paths.add_edge(u,v)
            directions.append((x,u))
        self.components = tuple(nx.connected_components(paths))
        self.owner = {w:i for i,c in enumerate(self.components) for w in c}
        self.arcs = tuple((self.owner[u],self.owner[v]) for u,v in directions)
        out = Counter(x for x,_ in self.arcs)
        if any(out[i] not in (0,2) for i in range(len(self.components))):
            raise ArithmeticError("a path must have two ends")
        self.loops = {u for u,v in self.arcs if u==v}
        self.graph = nx.Graph()
        self.graph.add_nodes_from(set(self.owner.values())-self.loops)
        self.graph.add_edges_from((u,v) for u,v in self.arcs if u not in self.loops and v not in self.loops)
        self.marker_cell,self.arity = self.label(marker)

    def label(self,marker):
        (i,d), = ((i,len(o.wires)) for i,c in enumerate(self.cells) for o in c if marker in o.labels)
        return i,d

    def marked(self,active):
        u,v = self.arcs[self.marker_cell]
        return int((0 if u not in active and v not in active else 1 if u in active else 2)==self.arity)

    def lift(self,active):
        active = set(active)
        if not active<=self.graph.nodes or any(u in active and v in active for u,v in self.arcs):
            raise ValueError("invalid independent set")
        chosen = []
        for i,(u,v) in enumerate(self.arcs):
            k = int(u in active)+2*int(v in active)
            o, = (o for o in self.cells[i] if len(o.wires)==k)
            chosen.extend(o.labels)
        if any(len({self.triples[e][j] for e in chosen})!=len(chosen) for j in range(3)):
            raise ArithmeticError("joint selection is not a matching")
        return tuple(sorted(chosen))

    def read(self,selected):
        s = set(selected)
        active = set()
        for i,c in enumerate(self.cells):
            o, = (o for o in c if set(o.labels)<=s)
            active.update(self.owner[w] for w in o.wires)
        if set(self.lift(active))!=s:
            raise ValueError("inconsistent rotation assignment")
        return active


def assignments(graph):
    """Small instances only."""
    vertices = sorted(graph)
    for mask in range(1<<len(vertices)):
        s = {v for i,v in enumerate(vertices) if mask>>i&1}
        if not any(u in s and v in s for u,v in graph.edges()):
            yield s
