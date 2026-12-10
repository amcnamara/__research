"""Route signed phase observations between neighboring received SAT bundles through unused pure names."""

from collections import defaultdict
from copy import copy

import networkx as nx

from binary_path_measurements_at_the_original_sat_cutoff import BinaryPathCut
from check_direction_basis_choices_on_original_planar_sat_words import measurement


def tetrahedral_gates(layout):
    """Each gate is an actual tip adjacent to the subdivision vertex of its recovered ornament."""
    old = len(layout.ref.old)
    nodes = layout.ref.nodes
    sites = []
    for start in range(old,len(nodes),12):
        for j in (2,7):
            sites.append((nodes[start+j],tuple(nodes[start+j+k] for k in (1,2))))
    return sites


class LocalBinaryCut:
    def __init__(self, layout, edges, target):
        gates = []
        self.attach = {}
        for parent,tips in tetrahedral_gates(layout)[:len(edges)]:
            gates.extend(tips)
            self.attach.update((v,parent) for v in tips)
        if len(gates) != 2*len(edges):
            raise ValueError("the recovered host has too few gate ornaments")
        received = copy(layout)
        received.order = gates+sorted(set(layout.graph)-set(gates))
        self.image = image = BinaryPathCut(received,edges,target)
        self.layout = received
        self.gates = set(gates)
        old_root = layout.ref.nodes[0]
        graph = layout.graph.subgraph(set(layout.graph)-self.gates)
        self.spine = graph.subgraph(nx.node_connected_component(graph,old_root))
        if not set(self.attach.values()) <= set(self.spine):
            raise ValueError("the gate ports do not all reach a common idle component")
        owner = {lit:v for v,ends in image.ends.items() for lit in ends}
        self.relay = defaultdict(list)
        local_equations = []
        used = set()
        reserved = set(layout.slots[0]+layout.slots[1])
        for index, variable in enumerate(image.variables):
            tips = {owner[lit]:(lit,ofs) for lit,ofs in image.paths[variable]}
            roots = sorted({self.attach[v] for v in tips})
            routes = set()
            for r in roots:
                routes.update(nx.shortest_path(self.spine,roots[0],r))
            at = dict(tips)
            for v in sorted(routes):
                candidates = [lit for lit in layout.mixed[v] if lit not in layout.opposite[v]
                              and lit not in image.ends[v] and lit!=layout.special[v]
                              and layout.layers[lit[0]] not in reserved]
                candidates.sort(key=lambda lit:layout.layers[lit[0]])
                if index>=len(candidates):
                    raise ValueError("the requested relay lanes exceed the receiving bank")
                lit = candidates[index]
                at[v] = lit,0
                self.relay[variable].append(lit)
                (name,),_ = measurement(layout.native,(lit,),0)
                used.add(name)
            links = list(nx.bfs_edges(self.spine.subgraph(routes),roots[0]))
            links.extend((v,self.attach[v]) for v in tips)
            assert len(links)+1==len(at)
            for u,v in links:
                assert layout.graph.has_edge(u,v)
                (a,x),(b,y) = at[u],at[v]
                local_equations.append(measurement(layout.native,(a,b),x^y))
        self.observations = tuple(row for row in image.observations
                                  if len(row[0])==1 and row[0][0] not in used) + tuple(local_equations)

    def section(self,bits):
        x = self.image.section(bits)
        for i,variable in enumerate(self.image.variables):
            for site,sign in self.relay[variable]:
                x = (x & ~(1<<site)) | ((sign ^ bits[i]) << site)
        return x
