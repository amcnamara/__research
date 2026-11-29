"""Give each graph edge a pool of actual exterior components with one freely placeable unused capacity."""

from collections import Counter,defaultdict
from dataclasses import dataclass
from itertools import pairwise

import networkx as nx

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from conditional_implication_moments import solve_gf2
from gaussian_witnesses_on_signed_ordinary_triples import loss
from reading_three_sat_inside_a_fixed_compact_parity_fiber import BalancedRows
from realizing_odd_words_on_covers_of_whole_components import optimize_component_orientations
from whole_component_pivot_laws import model_from_rows,phase


def vacancy_matching(slots,hole):
    """Match all compulsory layers away from a chosen actual component."""
    graph = nx.Graph()
    left = [('layer',i) for i in range(len(slots))]
    graph.add_nodes_from(left)
    for i,choices in enumerate(slots):
        graph.add_edges_from((left[i],('component',c)) for c in choices if c != hole)
    matching = nx.bipartite.maximum_matching(graph,top_nodes=left)
    if any(layer not in matching for layer in left):
        raise ValueError("the compulsory layers cannot leave the specified hole")
    return [matching[layer][1] for layer in left]


@dataclass
class EdgeLayers:
    compulsory: list
    tests: tuple

    def chosen_errors(self,color_u,color_v):
        equal = [j for j in (0,1) if not ((color_u^color_v) >> j)&1]
        demanding = [self.tests[j] for j in equal]
        hole = min(demanding[0] if demanding else self.tests[0])
        matching = vacancy_matching(self.compulsory,hole)
        errors = [layer[c] for layer,c in zip(self.compulsory,matching,strict=True)]
        for j,layer in enumerate(demanding):
            errors.append(layer[hole if j == 0 else min(layer)])
        return errors


@dataclass
class ColorSource:
    rows: list
    terminals: dict
    edges: dict
    half: int

    def extend(self,colors):
        if any(colors.get(v) not in (0,1,2,3) for v in self.terminals):
            raise ValueError("every graph terminal needs a color in range(4)")
        errors = {e for (u,v),layers in self.edges.items()
                  for e in layers.chosen_errors(colors[u],colors[v])}
        names = sorted({abs(v) for row in self.rows for v in row})
        index = {v:i for i,v in enumerate(names)}
        pins = [(1 << index[p],(colors[v] >> j)&1)
                for v,pair in self.terminals.items() for j,p in enumerate(pair)]
        equations = [(sum(1 << index[abs(v)] for v in row),phase(row) ^ (e in errors))
                     for e,row in enumerate(self.rows)]
        x = solve_gf2(pins+equations)
        if x is None:
            raise ArithmeticError("the matching prescription did not extend to the named rows")
        word = {v:(x >> i)&1 for v,i in index.items()}
        optimize_component_orientations(model_from_rows(self.rows,self.half),word)
        observed,overflow = observed_errors(self.rows,word,self.half)
        if (observed != errors or loss(self.rows,word) > overflow or
                overflow != sum(colors[u] == colors[v] for u,v in self.edges)):
            raise ArithmeticError("the returned word has the wrong actual component overflow")
        return word,overflow


def observed_errors(rows,word,half=15):
    model = model_from_rows(rows,half)
    owner = {v:c for c,sites in model.sites.items() for v in sites}
    errors = {e for e,row in enumerate(model.rows) if sum(word[abs(v)] ^ int(v < 0) for v in row)%2 == 0}
    counts = Counter(owner[abs(model.rows[e][1])] for e in errors)
    return errors,sum(k-1 for k in counts.values())


def exterior_binary_word(rows,half=15):
    model = model_from_rows(rows,half)
    bits = named_two_sat({v for sites in model.sites.values() for v in sites},[(a,b) for _,a,b in model.rows])
    if bits is None:
        return None
    word = bits|dict.fromkeys(model.pivots,0)
    if loss(model.rows,word):
        raise ArithmeticError("the exterior binary word failed an ordinary clause")
    return word


def place_layer(builder,cell,slots,anchors,terminals):
    """Add a charged full cell or a punctured two-terminal cell; each position may carry its one defect."""
    nodes = sorted(cell)
    if len(slots) != len(nodes) or len(set(slots)) != len(nodes):
        raise ValueError("each cycle of a layer needs a different actual component")
    socket = tuple(nx.find_cycle(cell)[0]) if terminals is not None else None
    pivots = {frozenset(edge):builder.fresh() for edge in cell.edges
              if socket is None or frozenset(edge) != frozenset(socket)}
    locations = {}
    first = len(builder.rows)
    for node,slot in zip(nodes,slots,strict=True):
        neighbors = sorted(cell[node])
        sites = [builder.fresh() for _ in neighbors]
        anchors[slot].append(sites[0])
        locations[slot] = len(builder.rows)
        for j,other in enumerate(neighbors):
            key = frozenset((node,other))
            p = pivots[key] if key in pivots else terminals[int(node != socket[0])]
            # Every cell has twice as many rows as graph edges. One flipped
            # pivot sign makes a complete cell compulsory or charges equal terminals.
            builder.rows.append((-p if len(builder.rows) == first else p,sites[j],sites[(j+1)%len(sites)]))
    return locations


def color_source(graph,cell,regular_slots,extra_slots,half=15):
    if (not graph or not nx.is_connected(graph) or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or graph.number_of_edges() == 0 or max(dict(graph.degree).values()) > half):
        raise ValueError("a connected simple bounded-degree graph with at least one edge is required")
    if (not cell or not nx.is_connected(cell) or cell.is_multigraph() or nx.number_of_selfloops(cell)
            or len(set(dict(cell.degree).values())) != 1 or min(dict(cell.degree).values()) < 3):
        raise ValueError("a connected, simple, regular cell of degree at least three is required")
    positions = sorted({x for slots in regular_slots for x in slots})
    K,L = len(positions),len(cell)
    if len(regular_slots) != K or len(extra_slots) != L or not set(extra_slots) <= set(positions):
        raise ValueError("the regular contact graph and the second terminal layer need compatible shores")
    contact = nx.Graph()
    for i,slots in enumerate(regular_slots):
        if len(set(slots)) != L or len(slots) != L:
            raise ValueError("a regular layer must have one distinct position per cell vertex")
        contact.add_edges_from((('layer',i),('component',c)) for c in slots)
    if not nx.is_connected(contact) or any(d != L for _,d in contact.degree):
        raise ValueError("the compulsory contact pattern must be a connected regular bipartite graph")
    builder = BalancedRows(1,half)
    terminals = {v:(builder.fresh(),builder.fresh()) for v in sorted(graph)}
    edges = {}
    for u,v in sorted(tuple(sorted(edge)) for edge in graph.edges):
        anchors = defaultdict(list)
        compulsory = [place_layer(builder,cell,slots,anchors,None) for slots in regular_slots[1:]]
        tests = tuple(place_layer(builder,cell,slots,anchors,(terminals[u][j],terminals[v][j]))
                      for j,slots in enumerate((regular_slots[0],extra_slots)))
        for c in positions:
            for a,b in pairwise(anchors[c]):
                builder.rows.append((builder.fresh(),a,b))
        edges[u,v] = EdgeLayers(compulsory,tests)
    rows = builder.finish()
    if not nx.is_connected(model_from_rows(rows,half).interaction):
        raise ArithmeticError("the compact verifier is disconnected")
    return ColorSource(rows,terminals,edges,half)
