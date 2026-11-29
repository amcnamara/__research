"""Named Tait starts, seam frames, and exact pin reachability on dodecahedral three-sums."""

from functools import cache
from itertools import permutations

import networkx as nx

from prescribed_edges_in_plane_cubic_even_factors import edge
from regular_completions_on_half_clique_permissions import normalized
from three_edge_cuts_for_pinned_plane_completions import dodeca_templates


CELL = nx.dodecahedral_graph()
EDGES = tuple(sorted(normalized(CELL.edges)))
LEFT, RIGHT = 12, 19
IN_PORTS = (11, 13, 16)
OUT_PORTS = (18, 3, 0)
PINS = ((0,1), (2,3), (4,17))
REFERENCE_MATCH = normalized(((0,19),(1,2),(3,4),(5,6),(7,8),
                              (9,13),(10,11),(12,16),(14,15),(17,18)))


@cache
def local_words():
    rows = []
    for values in permutations(range(3)):
        star = dict(zip((edge(0,v) for v in sorted(CELL[0])), values, strict=True))
        for inside in dodeca_templates()[8, values]:
            word = {**inside, **star}
            if tuple(word[edge(LEFT,v)] for v in IN_PORTS) == (0,1,2):
                rows.append(word)
    return tuple(sorted(rows, key=lambda w:tuple(w[e] for e in EDGES)))


def circuits(graph, word, colors):
    selected = nx.Graph()
    selected.add_nodes_from(graph)
    selected.add_edges_from(e for e,c in word.items() if c in colors)
    if any(d != 2 for _,d in selected.degree):
        raise ValueError("the two selected colors must form a spanning two-factor")
    return [normalized(selected.subgraph(part).edges) for part in nx.connected_components(selected)]


def transfers():
    free, avoid, only = ([[0]*3 for _ in range(3)] for _ in range(3))
    for word in local_words():
        used = {word[e] for e in PINS}
        outgoing = [word[edge(RIGHT,v)] for v in OUT_PORTS]
        for i in range(3):
            j = outgoing.index(i)
            free[i][j] += 1
            avoid[i][j] += int(i not in used)
            only[i][j] += int(used == {i})
    return free, avoid, only


def class_counts(marked):
    """Return reachable classes, passing named words, and all classes."""
    marked = tuple(marked)
    free, avoid, only = transfers()
    def subtotal(constrained):
        row = [1,1,1]
        for pin in marked:
            kernel = constrained if pin else free
            row = [sum(row[i]*kernel[i][j] for i in range(3)) for j in range(3)]
        return sum(row)
    single, double = subtotal(avoid), subtotal(only)
    total = len(local_words())**len(marked)
    return single-double+(total if not any(marked) else 0), 2*single, total


class DodecaChain:
    def __init__(self, count, marked=None):
        if count < 1:
            raise ValueError("at least one dodecahedron is required")
        self.count = count
        self.marked = tuple([True]*count if marked is None else marked)
        if len(self.marked) != count:
            raise ValueError("expected one prescribed-triple indicator per cell")
        self.sites = {}
        self.parts = []
        self.graph = nx.Graph()
        self.pins = set()
        matching = set()
        for i in range(count):
            for v in sorted(CELL):
                if (i > 0 and v == LEFT) or (i+1 < count and v == RIGHT):
                    continue
                self.sites[i,v] = len(self.sites)
            part = {e:edge(self.sites[i,e[0]], self.sites[i,e[1]]) for e in EDGES
                    if (i,e[0]) in self.sites and (i,e[1]) in self.sites}
            self.parts.append(part)
            self.graph.add_edges_from(part.values())
            matching.update(part[e] for e in REFERENCE_MATCH if e in part)
            if self.marked[i]:
                self.pins.update(part[e] for e in PINS)
        self.seams = []
        for i in range(count-1):
            seam = tuple(edge(self.sites[i,a],self.sites[i+1,b])
                         for a,b in zip(OUT_PORTS,IN_PORTS,strict=True))
            self.seams.append(seam)
            self.graph.add_edges_from(seam)
            matching.add(seam[2])
        self.reference = normalized(self.graph.edges)-matching
        self.pins = frozenset(self.pins)

    def lift(self, choices, frame=(0,1,2)):
        if len(choices) != self.count or set(frame) != {0,1,2} or len(frame) != 3:
            raise ValueError("expected a template per cell and an initial permutation")
        colors = {}
        words = local_words()
        for i,key in enumerate(choices):
            if not 0 <= key < len(words):
                raise ValueError("template outside the dodecahedral chart")
            template = words[key]
            colors.update((actual,frame[template[e]]) for e,actual in self.parts[i].items())
            if i+1 < self.count:
                frame = tuple(frame[template[edge(RIGHT,v)]] for v in OUT_PORTS)
                colors.update(zip(self.seams[i], frame, strict=True))
        return colors

    def read(self, colors):
        if (set(colors) != normalized(self.graph.edges)
                or any({colors[edge(v,w)] for w in self.graph[v]} != {0,1,2} for v in self.graph)):
            raise ValueError("expected a complete proper Tait coloring")
        words = local_words()
        choices = []
        for i,part in enumerate(self.parts):
            local = {e:colors[actual] for e,actual in part.items()}
            if i:
                local.update((edge(LEFT,v),colors[e]) for v,e in zip(IN_PORTS,self.seams[i-1],strict=True))
            if i+1 < self.count:
                local.update((edge(RIGHT,v),colors[e]) for v,e in zip(OUT_PORTS,self.seams[i],strict=True))
            frame = tuple(local[edge(LEFT,v)] for v in IN_PORTS)
            if i == 0:
                first = frame
            word = {e:frame.index(c) for e,c in local.items()}
            choices.append(words.index(word))
        return tuple(choices), first

    def passing_word(self):
        index = next(i for i,w in enumerate(local_words())
                     if all(w[e] != 2 for e in PINS) and w[edge(RIGHT,OUT_PORTS[2])] == 2)
        return self.lift([index]*self.count)

    def reachable_word(self, colors):
        self.read(colors)
        spare = {0,1,2}-{colors[e] for e in self.pins}
        if not spare:
            return None
        c = min(spare)
        return {e:(2 if x == c else c if x == 2 else x) for e,x in colors.items()}
