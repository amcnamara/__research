"""Exact open Tait-coloring tables for four cyclically ordered dangling edges."""

from collections import Counter
from functools import cache
from itertools import product

import networkx as nx

from prescribed_edges_in_plane_cubic_even_factors import edge
from regular_completions_on_half_clique_permissions import normalized
from selecting_nonseparating_matchings import matchings, neighbors


class FourPole:
    def __init__(self,graph,ports):
        self.graph = graph.copy()
        self.ports = tuple(ports)
        if (len(ports)!=4 or not set(ports)<=set(graph) or graph.is_multigraph() or graph.is_directed()
                or nx.number_of_selfloops(graph) or not nx.is_connected(graph)
                or any(graph.degree(v)+self.ports.count(v)!=3 for v in graph)):
            raise ValueError("expected four half edges completing a connected cubic piece")
        self.edges = sorted(normalized(graph.edges))
        self.rows = {}
        vertices = set(graph)
        adjacency = neighbors(self.edges,vertices)
        first_leaf = max(vertices)+1
        for mask in range(0,16):
            included = [ports[i] for i in range(4) if mask>>i&1]
            if mask.bit_count()%2 or len(set(included))!=len(included):
                continue
            for matched in matchings(adjacency,vertices-set(included)):
                paths = nx.Graph()
                paths.add_nodes_from(vertices)
                paths.add_edges_from(e for e in self.edges if e not in matched)
                for i,u in enumerate(ports):
                    if not mask>>i&1:
                        paths.add_edge(u,first_leaf+i)
                components = []
                for part in nx.connected_components(paths):
                    leaves = sorted(v for v in part if v>=first_leaf)
                    if not leaves and len(part)%2:
                        break
                    if leaves:
                        a,b = leaves
                        segment = nx.shortest_path(paths,a,b)
                    else:
                        start = min(part)
                        segment = [start,min(paths[start])]
                        while segment[-1]!=start:
                            nxt, = paths[segment[-1]].keys()-{segment[-2]}
                            segment.append(nxt)
                    components.append(tuple(edge(a,b) for a,b in zip(segment,segment[1:])))
                else:
                    match_bits = sum(1<<i for i,e in enumerate(self.edges) if e in matched)
                    for bits in product((0,1),repeat=len(components)):
                        colors = dict.fromkeys(matched,2)
                        for segment,bit in zip(components,bits):
                            colors.update({e:bit^(i%2) for i,e in enumerate(segment)})
                        boundary = tuple(2 if mask>>i&1 else colors[edge(v,first_leaf+i)]
                                         for i,v in enumerate(ports))
                        interior = tuple(colors[e] for e in self.edges)
                        self.rows.setdefault(match_bits,[]).append((boundary,interior))

    def selector(self,pins):
        pins = normalized(pins)
        if not pins<=set(self.edges):
            raise ValueError("unknown pin")
        return sum(1<<i for i,e in enumerate(self.edges) if e not in pins)

    def table(self,allowed):
        counts = {}
        for pattern,rows in self.rows.items():
            if pattern&~allowed==0:
                for boundary,_ in rows:
                    counts[boundary] = counts.get(boundary,0)+1
        return counts

    def memberships(self):
        return {(m,sum((c==2)<<i for i,c in enumerate(boundary)))
                for m,rows in self.rows.items() for boundary,_ in rows}

    def pins(self,allowed):
        return frozenset(e for i,e in enumerate(self.edges) if not allowed>>i&1)


def puncture(graph,a,b):
    planar,embedding = nx.check_planarity(graph)
    if not planar or not graph.has_edge(a,b):
        raise ValueError("puncture an edge of a plane graph")
    ports = []
    for v,w in ((a,b),(b,a)):
        neighbors_cw = list(embedding.neighbors_cw_order(v))
        at = neighbors_cw.index(w)
        ports.extend(neighbors_cw[at+1:]+neighbors_cw[:at])
    inside = graph.copy()
    inside.remove_nodes_from((a,b))
    return FourPole(inside,ports)


def equality_regions(pole):
    """All maximal-pin controls keeping one all-matched and one all-active interior word."""
    rows = pole.memberships()
    for left,m in rows:
        if m==0:
            for right,n in rows:
                if n==15:
                    allowed = left|right
                    masks = frozenset(k for w,k in rows if not w&~allowed)
                    yield allowed,masks


DODECA_PORTS = (10,19,2,8)
DODECA_BANS = normalized(((2,6),(3,19),(4,5),(5,15),(6,7),(8,9),(9,10),
                          (11,18),(12,13),(13,14),(16,17)))


@cache
def cell():
    graph = nx.dodecahedral_graph()
    graph.remove_nodes_from((0,1))
    piece = FourPole(graph,DODECA_PORTS)
    allowed = piece.selector(DODECA_BANS)
    words = {}
    for marked,rows in piece.rows.items():
        if not marked&~allowed:
            for boundary,interior in rows:
                words.setdefault(boundary,[]).append(interior)
    return piece,words


def gate_vertex(stage,v):
    return 18*stage+v-2


def rails(stage):
    left_top,left_bottom,right_bottom,right_top = DODECA_PORTS
    if stage%2:
        left_top,left_bottom = left_bottom,left_top
        right_top,right_bottom = right_bottom,right_top
    return tuple(gate_vertex(stage,v) for v in (left_top,left_bottom,right_top,right_bottom))


@cache
def equality_gate(stages=3):
    if stages not in (2,3):
        raise ValueError("use two or three cells")
    piece,_ = cell()
    graph = nx.Graph()
    pins = set()
    for stage in range(stages):
        graph.add_edges_from((gate_vertex(stage,a),gate_vertex(stage,b)) for a,b in piece.edges)
        pins.update(edge(gate_vertex(stage,a),gate_vertex(stage,b)) for a,b in DODECA_BANS)
        if stage:
            graph.add_edges_from(zip(rails(stage-1)[2:],rails(stage)[:2],strict=True))
    ports = (*rails(0)[:2],rails(stages-1)[3],rails(stages-1)[2])
    return graph,ports,frozenset(pins)


def gate_word(boundary,rng=None,*,stages=3):
    piece,options = cell()
    if len(boundary)!=4 or stages not in (2,3):
        raise ValueError("expected four ordered colors")
    selected = tuple(boundary)==(2,2,2,2)
    top,bottom = boundary[:2]
    if not selected and (top not in (0,1) or bottom not in (0,1)
                         or tuple(boundary[2:])!=(bottom^(stages%2),top^(stages%2))):
        raise ValueError("incompatible colors at four equal membership terminals")
    result = {}
    for stage in range(stages):
        if stage:
            result.update({edge(a,b):c for a,b,c in zip(rails(stage-1)[2:],rails(stage)[:2],(top,bottom))})
        a,b = (bottom,top) if stage%2 else (top,bottom)
        local = (2,2,2,2) if selected else (a,b,1-b,1-a)
        interior = options[local][0] if rng is None else rng.choice(options[local])
        result.update({edge(gate_vertex(stage,u),gate_vertex(stage,v)):c
                       for (u,v),c in zip(piece.edges,interior,strict=True)})
        if not selected:
            top,bottom = 1-top,1-bottom
    return result


@cache
def paired_variable():
    gate,ports,pins = equality_gate(2)
    graph = nx.Graph()
    for offset in (0,36):
        graph.add_edges_from((offset+a,offset+b) for a,b in gate.edges)
    graph.add_edge(ports[0],36+ports[0])
    boundary = (*ports[1:],*(36+p for p in reversed(ports[1:])))
    return graph,boundary,pins|{(36+a,36+b) for a,b in pins}


def paired_word(boundary,rng=None):
    if len(boundary)!=6 or not all(boundary[i]==boundary[i+1] for i in (0,2,4)):
        raise ValueError("a logical occurrence needs two equal edge colors")
    a,b,c = boundary[::2]
    if not ((a,b,c)==(2,2,2) or all(v in (0,1) for v in (a,b,c))):
        raise ValueError("inconsistent distinguished-color membership")
    _,ports,_ = equality_gate(2)
    word = gate_word((b,a,a,b),rng,stages=2)
    word.update({(36+u,36+v):k for (u,v),k in gate_word((b,c,c,b),rng,stages=2).items()})
    word[edge(ports[0],36+ports[0])] = b
    return word


class FourOccurrenceCompletion:
    """Replace degree-four variables of a plane positive exact-one source by cubic equality gates."""

    def __init__(self,clauses):
        self.rows = tuple(tuple(r) for r in clauses)
        degrees = Counter(v for r in self.rows for v in r)
        if (not degrees or set(degrees)!=set(range(len(degrees))) or set(degrees.values())!={4}
                or any(len(r)!=3 or len(set(r))!=3 for r in self.rows)):
            raise ValueError("expected three distinct sites per row and four occurrences per site")
        self.variables = len(degrees)
        incidence = nx.Graph()
        incidence.add_edges_from((v,self.variables+j) for j,row in enumerate(self.rows) for v in row)
        planar,embedding = nx.check_planarity(incidence)
        if not planar or not nx.is_connected(incidence):
            raise ValueError("expected a connected planar incidence graph")
        self.graph = nx.Graph()
        self.pins = set()
        self.address = {}
        self.order = []
        template,ports,bans = equality_gate()
        for v in range(self.variables):
            self.graph.add_edges_from((54*v+a,54*v+b) for a,b in template.edges)
            self.pins.update((54*v+a,54*v+b) for a,b in bans)
            clauses_at_v = tuple(k-self.variables for k in embedding.neighbors_cw_order(v))
            self.order.append(clauses_at_v)
            for j,p in zip(clauses_at_v,ports,strict=True):
                link = edge(54*v+p,54*self.variables+j)
                self.address[v,j] = link
                self.graph.add_edge(*link)
        self.pins = frozenset(self.pins)

    def phase_graph(self,chosen):
        chosen = set(chosen)
        if (not chosen<=set(range(self.variables)) or
                any(sum(v in chosen for v in row)!=1 for row in self.rows)):
            raise ValueError("assignment fails an exact-one clause")
        flags = nx.Graph()
        for v,ports in enumerate(self.order):
            if v not in chosen:
                flags.add_edges_from((((v,ports[0]),(v,ports[3])),((v,ports[1]),(v,ports[2]))))
        for j,row in enumerate(self.rows):
            left,right = [(v,j) for v in row if v not in chosen]
            flags.add_edge(left,right)
        return flags

    def lift(self,chosen,rng=None):
        chosen = set(chosen)
        flags = self.phase_graph(chosen)
        side = nx.bipartite.color(flags)
        if rng is not None:
            for group in nx.connected_components(flags):
                bit = rng.randrange(2)
                for mark in group:
                    side[mark] ^= bit
        word = {e:2 if v in chosen else side[v,j] for (v,j),e in self.address.items()}
        for v,ports in enumerate(self.order):
            local = gate_word(tuple(word[self.address[v,j]] for j in ports),rng)
            word.update({(54*v+a,54*v+b):c for (a,b),c in local.items()})
        return word

    def decode(self,colors):
        if (colors.keys()!=normalized(self.graph.edges) or any(colors[e]==2 for e in self.pins)
                or any({colors[edge(v,w)] for w in self.graph[v]}!={0,1,2} for v in self.graph)):
            raise ValueError("improper colored completion")
        chosen = {v for v,ports in enumerate(self.order) if colors[self.address[v,ports[0]]]==2}
        assert all((colors[e]==2)==(v in chosen) for (v,j),e in self.address.items())
        assert all(sum(v in chosen for v in row)==1 for row in self.rows)
        return chosen


class CubicOccurrenceCompletion:
    """Use two edges per incidence of a planar cubic monotone 1-in-3 formula."""

    def __init__(self,clauses):
        self.rows = tuple(tuple(r) for r in clauses)
        self.n = len(self.rows)
        degrees = Counter(v for r in self.rows for v in r)
        if (not degrees or set(degrees)!=set(range(self.n)) or set(degrees.values())!={3}
                or any(len(r)!=3 or len(set(r))!=3 for r in self.rows)):
            raise ValueError("expected a numbered positive cubic exact-one instance")
        incidence = nx.Graph()
        incidence.add_edges_from((v,self.n+j) for j,r in enumerate(self.rows) for v in r)
        planar,embedding = nx.check_planarity(incidence)
        if not planar:
            raise ValueError("expected a plane incidence graph")
        variable,ports,variable_pins = paired_variable()
        self.graph = nx.Graph()
        self.pins = set()
        self.links = {}
        self.by_variable = [tuple(k-self.n for k in embedding.neighbors_cw_order(v)) for v in range(self.n)]
        self.by_clause = [tuple(embedding.neighbors_cw_order(self.n+j)) for j in range(self.n)]
        for v in range(self.n):
            self.graph.add_edges_from((72*v+a,72*v+b) for a,b in variable.edges)
            self.pins.update((72*v+a,72*v+b) for a,b in variable_pins)
        for j,row in enumerate(self.by_clause):
            center = 72*self.n+4*j
            leaves = [center+i for i in (1,2,3)]
            self.graph.add_edges_from((center,w) for w in leaves)
            for i,v in enumerate(row):
                k = self.by_variable[v].index(j)
                left,right = (72*v+p for p in ports[2*k:2*k+2])
                links = (edge(left,leaves[(i+1)%3]),edge(right,leaves[i]))
                self.links[v,j] = links
                self.graph.add_edges_from(links)
        # Join different source components on edges of active color. At a
        # two-edge cut, parity forces the two joining colors to agree.
        self.joins = []
        carrier = None
        for component in nx.connected_components(incidence):
            v = min(component)
            second = min((72*v+a,72*v+b) for a,b in variable_pins)
            if carrier is None:
                carrier = second
                continue
            fresh = frozenset(edge(a,b) for a,b in self.graph.edges
                              if (a//72 if a<72*self.n else self.n+(a-72*self.n)//4) in component)
            links = tuple(edge(a,b) for a,b in zip(carrier,second,strict=True))
            self.graph.remove_edges_from((carrier,second))
            self.graph.add_edges_from(links)
            self.pins.difference_update((carrier,second))
            self.pins.update(links)
            self.joins.append((carrier,second,links,fresh))
            carrier = links[0]
        self.pins = frozenset(self.pins)

    def lift(self,chosen,rng=None):
        chosen = set(chosen)
        if not chosen<=set(range(self.n)):
            raise ValueError("unknown variable")
        word = {}
        for j,row in enumerate(self.by_clause):
            if sum(v in chosen for v in row)!=1:
                raise ValueError("assignment fails an exact-one clause")
            bit = rng.randrange(2) if rng is not None else 0
            active = iter((bit,1-bit))
            colors = [2 if v in chosen else next(active) for v in row]
            center = 72*self.n+4*j
            for i,(v,c) in enumerate(zip(row,colors)):
                word.update(dict.fromkeys(self.links[v,j],c))
                word[center,center+1+i] = 3-colors[i-1]-c
        for v,occs in enumerate(self.by_variable):
            outer = tuple(word[e] for j in occs for e in self.links[v,j])
            word.update({(72*v+a,72*v+b):c for (a,b),c in paired_word(outer,rng).items()})
        for first,second,links,fresh in self.joins:
            if word[first]!=word[second]:
                for e in fresh:
                    if word[e]!=2:
                        word[e] ^= 1
            color = word.pop(first)
            assert word.pop(second)==color
            word.update(dict.fromkeys(links,color))
        return word

    def decode(self,word):
        if (word.keys()!=normalized(self.graph.edges) or any(word[e]==2 for e in self.pins)
                or any({word[edge(v,w)] for w in self.graph[v]}!={0,1,2} for v in self.graph)):
            raise ValueError("invalid complete Tait coloring")
        chosen = {v for v,occs in enumerate(self.by_variable) if word[self.links[v,occs[0]][0]]==2}
        assert all(word[a]==word[b] and (word[a]==2)==(v in chosen) for (v,j),(a,b) in self.links.items())
        assert all(sum(v in chosen for v in r)==1 for r in self.rows)
        return chosen
