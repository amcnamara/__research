"""Contract three-edge cuts of pinned plane cubic graphs and lift the full coloring."""

from functools import cache
from itertools import permutations, product

import networkx as nx

from prescribed_edges_in_plane_cubic_even_factors import PlanePins, edge
from regular_completions_on_half_clique_permissions import color_from_half_set, factor_cycles, normalized
from selecting_nonseparating_matchings import matchings, neighbors


def split_side(graph, root):
    """Find a smallest nontrivial three-cut shore away from root, on a 3-edge-connected input."""
    planar, embedding = nx.check_planarity(graph)
    if not planar:
        raise ValueError("expected a plane graph")
    sides = {}
    seen = set()
    index = 0
    for a,b in embedding.edges:
        if (a,b) not in seen:
            face = embedding.traverse_face(a,b,seen)
            for v,w in zip(face,face[1:]+face[:1]):
                sides[v,w] = index
            index += 1
    dual = nx.Graph()
    for v,w in graph.edges:
        a,b = sides[v,w],sides[w,v]
        if a == b or dual.has_edge(a,b):
            raise ValueError("expected a three-edge-connected plane graph")
        dual.add_edge(a,b,primal=edge(v,w))
    best = None
    for a in dual:
        for b in dual[a]:
            if b <= a:
                continue
            for c in dual[a].keys() & dual[b].keys():
                if c <= b:
                    continue
                cut = tuple(dual[u][v]["primal"] for u,v in ((a,b),(b,c),(c,a)))
                if set(cut[0]).intersection(*cut[1:]):
                    continue
                removed = nx.restricted_view(graph,[],cut)
                shore = set(graph) - nx.node_connected_component(removed,root)
                if best is None or len(shore) < len(best):
                    best = shore
    return best


def matching_coloring(graph, matching):
    ids = {v:i for i,v in enumerate(graph)}
    inverse = {i:v for v,i in ids.items()}
    compact = nx.relabel_nodes(graph,ids)
    rest = normalized((ids[a],ids[b]) for a,b in graph.edges if edge(a,b) not in matching)
    rings = factor_cycles(len(graph),rest)
    if any(len(r)%2 for r in rings):
        return None
    chosen = {v for r in rings for v in r[::2]}
    word = color_from_half_set(compact,rest,chosen)
    return {edge(inverse[a],inverse[b]):c for (a,b),c in word.items()}


def decision_search(graph, forbidden, *, oracle=None):
    """At each oracle call supply an actual allowed matching; expand its YES by self-reduction."""
    allowed = graph.copy()
    allowed.remove_edges_from(forbidden)
    if nx.is_bipartite(graph):
        colors = nx.bipartite.color(graph)
        mate = nx.bipartite.maximum_matching(allowed,top_nodes={v for v in graph if not colors[v]})
        return matching_coloring(graph,normalized(mate.items())) if len(mate) == len(graph) else None
    if oracle is None:
        names = {v:i for i,v in enumerate(graph)}
        compact = nx.relabel_nodes(graph,names)
        answer = PlanePins(compact).solve(edge(names[a],names[b]) for a,b in forbidden)
        if answer is None:
            return None
        _,factor,half = answer
        word = color_from_half_set(compact,factor,half)
        return {edge(a,b):word[edge(names[a],names[b])] for a,b in graph.edges}
    all_edges = normalized(graph.edges)

    def query(banned):
        pool = graph.copy()
        pool.remove_edges_from(banned)
        matching = normalized(nx.max_weight_matching(pool,maxcardinality=True,weight=None))
        return 2*len(matching) == len(graph) and oracle(graph,banned,all_edges-matching)

    banned = set(forbidden)
    if not query(banned):
        return None
    for e in sorted(all_edges-banned):
        if query(banned|{e}):
            banned.add(e)
    return matching_coloring(graph,all_edges-banned)


class CutTransfer:
    """Original edge labels identify the same three colors on the two capped shores."""

    def __init__(self,graph,patches=None):
        if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
                or any(d != 3 for _,d in graph.degree()) or set(graph) != set(range(len(graph)))
                or len(graph)<4 or not nx.is_connected(graph) or not nx.check_planarity(graph)[0]):
            raise ValueError("expected a connected numbered simple plane cubic graph")
        current = graph.copy()
        for a,b in current.edges:
            current[a][b]["source"] = edge(a,b)
        self.source = normalized(graph.edges)
        self.parts = []
        root = min(current)
        if patches is None and nx.edge_connectivity(graph) < 3:
            raise ValueError("automatic decomposition requires three-edge-connectivity")
        schedule = None if patches is None else iter(patches)
        while True:
            side = split_side(current,root) if schedule is None else next(schedule,None)
            if side is None:
                break
            side = set(side)
            if len(side)<2 or not side < set(current) or len(current)-len(side)<2:
                raise ValueError("expected a nontrivial current shore")
            cut = [(a,b,current[a][b]["source"]) for a in side for b in current[a] if b not in side]
            if len(cut)!=3 or len({a for a,_,_ in cut})!=3 or len({b for _,b,_ in cut})!=3:
                raise ValueError("expected a three-edge cut with distinct ports")
            cap = len(graph)+len(self.parts)
            part = current.subgraph(side).copy()
            current.remove_nodes_from(side)
            for a,b,label in cut:
                part.add_edge(a,cap,source=label)
                current.add_edge(b,cap,source=label)
            self.parts.append((cap,part))
        self.root = current

    def solve(self,pins,*,oracle=None):
        pins = normalized(pins)
        if not pins <= self.source:
            raise ValueError("unknown prescribed edge")
        replies = {}

        def constraints(part):
            banned = set()
            for a,b,data in part.edges(data=True):
                label = data["source"]
                if label in pins or any(v in replies and label not in replies[v] for v in (a,b)):
                    banned.add(edge(a,b))
            return banned

        def labelled(part,word):
            return {part[a][b]["source"]:c for (a,b),c in word.items()}

        for cap,part in self.parts:
            banned = constraints(part)
            ports = {edge(cap,v) for v in part[cap]}
            choices = {}
            for e in ports-banned:
                word = decision_search(part,banned | (ports-{e}),oracle=oracle)
                if word is not None:
                    choices[part.edges[e]["source"]] = labelled(part,word)
            if not choices:
                return None
            replies[cap] = choices
        root_word = decision_search(self.root,constraints(self.root),oracle=oracle)
        if root_word is None:
            return None
        word = labelled(self.root,root_word)
        for cap,part in reversed(self.parts):
            labels = [part[cap][v]["source"] for v in part[cap]]
            unique, = [e for e in labels if word[e] == 2]
            template = replies[cap][unique]
            other = next(e for e in labels if e != unique)
            swap = word[other] ^ template[other]
            for e,c in template.items():
                actual = c if c == 2 else c ^ swap
                assert e not in word or word[e] == actual
                word[e] = actual
        assert word.keys() == self.source and all(word[e] != 2 for e in pins)
        return word


ACTIVE, MATCHED = 1, 2


def smallest_two_shore(graph,root):
    """Edges have unique integer keys, including parallel virtual cap edges."""
    if len(graph)<=2:
        return None
    if graph.number_of_edges()==nx.Graph(graph).number_of_edges() and nx.edge_connectivity(nx.Graph(graph))>=3:
        return None
    best = None
    for a,b,key in list(graph.edges(keys=True)):
        graph.remove_edge(a,b,key)
        for u,v in list(nx.bridges(graph)):
            other, = graph[u][v]
            if other<=key:
                continue
            graph.remove_edge(u,v,other)
            shore = set(graph)-nx.node_connected_component(graph,root)
            graph.add_edge(u,v,key=other)
            if best is None or len(shore)<len(best):
                best = shore
        graph.add_edge(a,b,key=key)
    return best


def solve_uncut(graph,states,oracle):
    """A cubic bridgeless piece with no two-cut is simple or a triple parallel edge."""
    links = list(graph.edges(keys=True))
    if len(graph)==2:
        assert len(links)==3
        for colors in permutations(range(3)):
            if all(states[k] & (MATCHED if c==2 else ACTIVE) for (_,_,k),c in zip(links,colors)):
                return {k:c for (_,_,k),c in zip(links,colors)}
        return None
    names = {v:i for i,v in enumerate(graph)}
    plain = nx.Graph()
    by_edge = {}
    for a,b,key in links:
        e = edge(names[a],names[b])
        plain.add_edge(*e)
        by_edge[e] = key
    assert len(by_edge)==len(links)
    banned = set()
    for e,key in by_edge.items():
        if not states[key]&MATCHED:
            banned.add(e)
        if not states[key]&ACTIVE:
            a,b = e
            banned.update(edge(a,u) for u in plain[a] if u!=b)
    answer = CutTransfer(plain).solve(banned,oracle=oracle)
    return None if answer is None else {by_edge[e]:c for e,c in answer.items()}


def all_cuts(graph,pins,*,oracle=None):
    """Reduce an arbitrary connected simple plane cubic decision to cyclically four-edge-connected ones."""
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or any(deg!=3 for _,deg in graph.degree) or set(graph)!=set(range(len(graph)))
            or len(graph)<4 or not nx.is_connected(graph) or not nx.check_planarity(graph)[0]):
        raise ValueError("expected a numbered connected simple plane cubic graph")
    original = sorted(normalized(graph.edges))
    pins = normalized(pins)
    if not pins<=set(original):
        raise ValueError("unknown prescribed edge")
    if any(nx.bridges(graph)):
        return None
    current = nx.MultiGraph()
    states = {}
    for key,(a,b) in enumerate(original):
        current.add_edge(a,b,key=key)
        states[key] = ACTIVE if (a,b) in pins else ACTIVE|MATCHED
    history = []
    root = min(current)
    while (side:=smallest_two_shore(current,root)) is not None:
        ends = [(a,b,k) for a in side for b in current[a] if b not in side for k in current[a][b]]
        (u,a,k),(v,b,l) = ends
        assert u!=v and a!=b
        cap = len(states)
        local = current.subgraph(side).copy()
        local.add_edge(u,v,key=cap)
        allowed = states[k]&states[l]
        choices = {}
        for kind in (ACTIVE,MATCHED):
            if kind&allowed:
                states[cap] = kind
                result = solve_uncut(local,states,oracle)
                if result is not None:
                    choices[kind] = result
        if not choices:
            return None
        states[cap] = sum(choices)
        current.remove_nodes_from(side)
        current.add_edge(a,b,key=cap)
        history.append((cap,k,l,choices))
    coloring = solve_uncut(current,states,oracle)
    if coloring is None:
        return None
    for cap,k,l,choices in reversed(history):
        color = coloring.pop(cap)
        local = choices[MATCHED if color==2 else ACTIVE]
        swap = local[cap]^color
        coloring[k] = coloring[l] = color
        coloring.update({e:(c if c==2 else c^swap) for e,c in local.items() if e!=cap})
    return {e:coloring[k] for k,e in enumerate(original)}


# The three neighbors of site zero in NetworkX's dodecahedron are 1, 10, 19.
# Bit i permits the distinguished matching at the i-th sorted boundary site.
DODECA_PINS = (
    ((1,2),(4,5),(7,14),(9,10),(18,19)),
    ((1,2),(3,19),(5,15),(6,7),(9,10),(11,12)),
    ((1,2),(5,15),(6,7),(10,11),(12,13),(18,19)),
    ((1,2),(3,19),(5,15),(6,7),(9,10)),
    ((1,2),(3,19),(4,5),(10,11),(13,14),(15,16)),
    ((1,2),(4,5),(7,14),(18,19)),
    ((1,2),(4,5),(9,10),(18,19)),
    ((1,2),(3,4),(9,10),(15,16),(18,19)),
)


def dodeca_layout(graph,masks,*,bare=False):
    """Realize arbitrary root lists using disjoint internal pins and one common legal factor."""
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or set(graph) != set(range(len(graph))) or set(masks) != set(graph)
            or any(d!=3 for _,d in graph.degree()) or any(m not in range(8) for m in masks.values())):
        raise ValueError("expected a numbered cubic root and one three-bit mask per vertex")
    block = nx.dodecahedral_graph()
    ports = sorted(block[0])
    block.remove_node(0)
    # Keep the common reference independent of all root masks.
    reserve = ((2,3),(4,17),(5,6),(7,8),(9,13),(11,18),(12,16),(14,15))
    if bare and any(m!=7 for m in masks.values()):
        raise ValueError("a bare expansion requires all ports available")
    output = nx.Graph()
    pins,matching,joins = set(),set(),{}
    patches = []
    port_map = {}
    for v in graph:
        names = {u:19*v+u-1 for u in block}
        patches.append(set(names.values()))
        output.add_edges_from((names[a],names[b]) for a,b in block.edges)
        if not bare:
            pins.update(edge(names[a],names[b]) for a,b in DODECA_PINS[masks[v]])
        matching.update(edge(names[a],names[b]) for a,b in reserve)
        port_map.update({(v,w):names[u] for w,u in zip(sorted(graph[v]),ports,strict=True)})
    for a,b in graph.edges:
        joining = edge(port_map[a,b],port_map[b,a])
        output.add_edge(*joining)
        joins[edge(a,b)] = joining
        matching.add(joining)
    return output,frozenset(pins),normalized(output.edges)-matching,patches,joins


@cache
def dodeca_templates():
    """Enumerate all internal colorings for each fully specified three-port boundary."""
    block = nx.dodecahedral_graph()
    edges = normalized(block.edges)
    ports = sorted(block[0])
    chart = {}
    for matching in matchings(neighbors(edges,set(block)),set(block)):
        rings = factor_cycles(len(block),edges-matching)
        if any(len(r)%2 for r in rings):
            continue
        for bits in product((0,1),repeat=len(rings)):
            half = {v for r,b in zip(rings,bits,strict=True) for v in r[b::2]}
            word = color_from_half_set(block,edges-matching,half)
            boundary = tuple(word[0,u] for u in ports)
            inner = {e:c for e,c in word.items() if 0 not in e}
            for mode,pins in enumerate((*DODECA_PINS,())):
                if matching.isdisjoint(pins):
                    chart.setdefault((mode,boundary),[]).append(inner)
    return chart


def lift_dodeca(graph,masks,joins,root_word,*,bare=False,rng=None):
    """Lift a labelled root coloring, uniformly among the ten choices on each bare block."""
    templates = dodeca_templates()
    result = {new:root_word[e] for e,new in joins.items()}
    for v in graph:
        boundary = tuple(root_word[edge(v,w)] for w in sorted(graph[v]))
        options = templates.get((8 if bare else masks[v],boundary),())
        if not options:
            raise ValueError("root coloring violates its port lists")
        inner = options[0] if rng is None else rng.choice(options)
        result.update({(19*v+a-1,19*v+b-1):c for (a,b),c in inner.items()})
    return result


def spread_once(graph,pins,reference):
    """Transport the marked original edges and any supplied legal factor to a bare expansion."""
    reference = normalized(reference)
    pins = normalized(pins)
    if not pins <= reference <= normalized(graph.edges):
        raise ValueError("illegal starting reference")
    factor_cycles(len(graph),reference)
    output,_,_,patches,joins = dodeca_layout(graph,dict.fromkeys(graph,7),bare=True)
    matching = {f for e,f in joins.items() if e not in reference}
    templates = dodeca_templates()
    for v in graph:
        active = iter((0,1))
        boundary = tuple(next(active) if edge(v,w) in reference else 2 for w in sorted(graph[v]))
        inner = templates[8,boundary][0]
        matching.update((19*v+a-1,19*v+b-1) for (a,b),c in inner.items() if c==2)
    return output,frozenset(joins[e] for e in pins),normalized(output.edges)-matching,patches,joins
