"""Route signed phase observations between neighboring received SAT bundles through unused pure names."""

from collections import defaultdict
from copy import copy

import networkx as nx

from binary_path_measurements_at_the_original_sat_cutoff import BinaryPathCut
from check_direction_basis_choices_on_original_planar_sat_words import measurement
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print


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
    def __init__(self, layout, edges, target, *, gate_positions=None, connected_regions=None,
                 padding_positions=None):
        edges = tuple(edges)
        self.attach = {}
        if (gate_positions is None) != (connected_regions is None):
            raise ValueError("supply both a gate list and its connected signal regions")
        if gate_positions is None:
            gates = []
            for parent,tips in tetrahedral_gates(layout)[:len(edges)]:
                gates.extend(tips)
                self.attach.update((v,parent) for v in tips)
        else:
            gates = list(gate_positions)
        if len(gates) != 2*len(edges) or len(set(gates)) != len(gates) or not set(gates)<=set(layout.graph):
            raise ValueError("expected two distinct received gate bundles per signed request")
        received = copy(layout)
        padding = sorted(set(layout.graph)-set(gates)) if padding_positions is None else list(padding_positions)
        received.order = gates+padding
        self.image = image = BinaryPathCut(received,edges,target)
        self.layout = received
        self.gates = set(gates)
        if connected_regions is None:
            old_root = layout.ref.nodes[0]
            graph = layout.graph.subgraph(set(layout.graph)-self.gates)
            self.spine = graph.subgraph(nx.node_connected_component(graph,old_root))
            if not set(self.attach.values()) <= set(self.spine):
                raise ValueError("the gate ports do not all reach a common idle component")
        elif set(connected_regions)!=set(image.variables):
            raise ValueError("the producer needs one connected region per transmitted phase")
        owner = {lit:v for v,ends in image.ends.items() for lit in ends}
        self.relay = defaultdict(list)
        local_equations = []
        used = set()
        self.regions = {}
        occupants = defaultdict(int)
        reserved = set(layout.slots[0]+layout.slots[1])
        for index, variable in enumerate(image.variables):
            tips = {owner[lit]:(lit,ofs) for lit,ofs in image.paths[variable]}
            if connected_regions is None:
                roots = sorted({self.attach[v] for v in tips})
                routes = set()
                for r in roots:
                    routes.update(nx.shortest_path(self.spine,roots[0],r))
                links = list(nx.bfs_edges(self.spine.subgraph(routes),roots[0]))
                links.extend((v,self.attach[v]) for v in tips)
            else:
                region = set(connected_regions[variable])
                if region & self.gates != set(tips) or not region<=set(layout.graph):
                    raise ValueError("a routed signal has a missing or extraneous gate")
                routes = region-self.gates
                links = list(nx.bfs_edges(layout.graph.subgraph(region),min(tips)))
            self.regions[variable] = frozenset(routes|set(tips))
            at = dict(tips)
            for v in sorted(routes):
                candidates = [lit for lit in layout.mixed[v] if lit not in layout.opposite[v]
                              and lit not in image.ends[v] and lit!=layout.special[v]
                              and layout.layers[lit[0]] not in reserved]
                candidates.sort(key=lambda lit:layout.layers[lit[0]])
                slot = index if connected_regions is None else occupants[v]
                if slot>=len(candidates):
                    raise ValueError("the requested relay lanes exceed the receiving bank")
                lit = candidates[slot]
                occupants[v] += 1
                at[v] = lit,0
                self.relay[variable].append(lit)
                (name,),_ = measurement(layout.native,(lit,),0)
                used.add(name)
            if len(links)+1!=len(at):
                raise ValueError("the proposed relay region is disconnected")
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


def emit_connected_routes(graph, footprints, gates, edges, target, decorated, *, repeats=None, seed=978211):
    """Transport the producer's routing into actual numbered names. Witness bits are unnecessary."""
    emitted = independent_set_print(graph,decorated,repeats=repeats,seed=seed)
    layout = MeasuredCoverLanes(emitted.native.printed,compact_prefix=False)
    received = {mask:i for i,mask in enumerate(layout.ref.bundles)}
    # The public printer orders original vertices by their incoming names.
    names = {v:received[emitted.masks[i]] for i,v in enumerate(sorted(graph))}
    gates = list(gates)
    padding = sorted(set(graph)-set(gates))
    criterion = LocalBinaryCut(layout,edges,target,gate_positions=[names[t] for t in gates],
                               connected_regions={u:{names[v] for v in vs} for u,vs in footprints.items()},
                               padding_positions=[names[t] for t in padding])
    return layout.native.printed,criterion
