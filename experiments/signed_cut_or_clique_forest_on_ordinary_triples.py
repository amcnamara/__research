"""Preserve the original ternary optimization when a signed-cut guarantee falls short."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product

import networkx as nx

from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word, loss
from minimizing_planar_fano_bands import Factor, eliminate
from recovering_signed_five_row_paths import recover_printed_junctions


def signed_graph(rows):
    graph = nx.Graph()
    repeated = 0
    for row in rows:
        if len(row) != 3 or not all(row) or len(set(map(abs, row))) != 3:
            raise ValueError("expected proper signed triples")
        for a, b in combinations(row, 2):
            u, v = sorted((abs(a), abs(b)))
            difference = 1 ^ (a < 0) ^ (b < 0)
            if graph.has_edge(u, v):
                repeated += 1
                graph.add_edge(u, -repeated, parity=0)
                graph.add_edge(-repeated, v, parity=difference)
            else:
                graph.add_edge(u, v, parity=difference)
    if not graph or not nx.is_connected(graph):
        raise ValueError("expected a nonempty connected source")
    return graph, repeated


def matched(graph, word):
    return sum((word[u] ^ word[v]) == p for u,v,p in graph.edges.data("parity"))


def antibalanced_clique(graph, sites):
    """Return a switch making all edges prefer unequal bits, or None."""
    sites = sorted(sites)
    if not sites:
        return {}
    root = sites[0]
    frame = {root: 0}
    for v in sites[1:]:
        if v not in graph[root]:
            return None
        frame[v] = 1 ^ graph[root][v]["parity"]
    for u,v in combinations(sites[1:],2):
        if v not in graph[u] or graph[u][v]["parity"] != (1 ^ frame[u] ^ frame[v]):
            return None
    return frame


@dataclass
class Step:
    rule: int
    marked: tuple
    clique: dict
    reward: int

    @property
    def removed(self):
        return set(self.marked) | self.clique.keys()


def parts_after(graph, deleted):
    return list(nx.connected_components(graph.subgraph(graph.nodes - set(deleted))))


def reduction(graph):
    """Find one signed Max Cut ATLB reduction (Crowston et al., rules 1--7)."""
    cuts = set(nx.articulation_points(graph))
    for block in nx.biconnected_components(graph):
        joints = block & cuts
        if len(joints) <= 1:
            switch = antibalanced_clique(graph, block)
            if switch is not None:
                joint = min(joints or block)
                del switch[joint]
                return Step(5, (), switch, 0)

    for b in graph:
        for a,c in combinations(graph[b],2):
            triple = (a,b,c)
            if c not in graph[a]:
                if len(parts_after(graph,triple)) == 1:
                    return Step(6, triple, {}, 1)
            elif a < b and c < b:
                parity = graph[a][b]["parity"] ^ graph[b][c]["parity"] ^ graph[a][c]["parity"]
                if parity == 0:
                    pieces = parts_after(graph,triple)
                    if len(pieces) == 1:
                        return Step(1, triple, {}, 3)
                    if len(pieces) == 2:
                        for component in pieces:
                            switch = antibalanced_clique(graph,component)
                            if switch is not None:
                                return Step(2, triple, switch, 2)

    for v in graph:
        for component in parts_after(graph,(v,)):
            switch = antibalanced_clique(graph,component)
            if switch is None:
                continue
            for a,b in combinations(sorted(component),2):
                av,bv = a in graph[v], b in graph[v]
                if av != bv:
                    rule,reward = 3,2
                elif av and (graph[v][a]["parity"] ^ graph[v][b]["parity"]) == graph[a][b]["parity"]:
                    rule,reward = 4,4
                else:
                    continue
                if len(parts_after(graph,(a,b))) == 1:
                    return Step(rule, (a,b), {}, reward)

    for a,b in combinations(graph,2):
        if b in graph[a]:
            continue
        pieces = parts_after(graph,(a,b))
        if len(pieces) == 2:
            for component in pieces:
                switch = antibalanced_clique(graph, component | {a})
                if switch is not None and antibalanced_clique(graph,component | {b}) is not None:
                    del switch[a]
                    return Step(7, (a,b), switch, 1)
    raise ArithmeticError("no signed-cut reduction on a connected graph with at least four sites")


def extend(graph, step, word):
    """Optimize a removed clique with at most three extra vertices against the fixed cut."""
    removed = step.removed
    edges = [(u,v,p) for u in sorted(removed) for _,v,p in graph.edges(u,data="parity")
             if v in word or (v in removed and u < v)]
    best_score, best_bits = -1, None
    for bits in product((0,1), repeat=len(step.marked)):
        extra = dict(zip(step.marked,bits))
        outside = word | extra
        unary = {v: [0,0] for v in step.clique}
        fixed_edges = 0
        for u,v,p in edges:
            if u in step.clique and v in step.clique:
                continue
            if u not in step.clique and v not in step.clique:
                fixed_edges += (outside[u] ^ outside[v]) == p
                continue
            if v in step.clique:
                u,v = v,u
            unary[u][outside[v] ^ p ^ step.clique[u]] += 1
        order = sorted(unary, key=lambda v: (unary[v][0]-unary[v][1],v))
        subtotal = fixed_edges + sum(pair[0] for pair in unary.values())
        size = len(order)
        for ones in range(size+1):
            score = subtotal + ones*(size-ones)
            if score > best_score:
                best_score = score
                best_bits = extra | {v: step.clique[v] ^ (i < ones) for i,v in enumerate(order)}
            if ones < size:
                v = order[ones]
                subtotal += unary[v][1]-unary[v][0]
    if 4*best_score < 2*len(edges) + len(removed) + step.reward:
        raise ArithmeticError("extension lost the signed-cut quarter-excess certificate")
    word.update(best_bits)


def cut_decomposition(graph):
    current = graph.copy()
    steps = []
    while len(current) > 3:
        step = reduction(current)
        steps.append(step)
        current.remove_nodes_from(step.removed)
    sites = sorted(current)
    word = max((dict(zip(sites,x)) for x in product((0,1),repeat=len(sites))),
               key=lambda x: matched(current,x))
    for step in reversed(steps):
        extend(graph,step,word)
    marked = {v for step in steps for v in step.marked}
    return word, marked, steps


def signed_pair_count(rows, raw):
    return sum((raw[abs(a)] ^ (a<0)) != (raw[abs(b)] ^ (b<0))
               for row in rows for a,b in combinations(row,2))


def exact_order(graph, old_marked):
    """Eliminate simplicial vertices of the old clique forest before the marked sites."""
    forest = graph.subgraph([v for v in graph if v > 0 and v not in old_marked]).copy()
    blocks = list(nx.biconnected_components(forest))
    if any(forest.subgraph(block).number_of_edges() != len(block)*(len(block)-1)//2 for block in blocks):
        raise ArithmeticError("old primal residual is not a forest of cliques")
    largest = max((len(b) for b in blocks), default=int(bool(forest)))
    order = []
    while forest:
        for v in forest:
            if all(forest.has_edge(a,b) for a,b in combinations(forest[v],2)):
                break
        else:
            raise ArithmeticError("missing simplicial vertex in old primal residual")
        order.append(v)
        forest.remove_node(v)
    return order+sorted(old_marked), largest+len(old_marked)


@dataclass
class Result:
    raw: dict
    failures: int
    mode: str
    repeats: int
    parameter: int
    marked: int
    width: int
    cut_score: int


def construct(rows, log_factor=1):
    """A bounded-time witness test. Increase the fixed logarithmic width budget if needed."""
    rows = tuple(tuple(row) for row in rows)
    if not isinstance(log_factor,int) or log_factor < 0:
        raise ValueError("log_factor must be a nonnegative integer")
    graph, repeats = signed_graph(rows)
    s = len(rows)
    allowed = (3*s-1)//32
    target = 2*(s-2*allowed-1) + repeats
    parameter = max(0, 4*target - 2*graph.number_of_edges() - len(graph) + 1)
    cut, marked, steps = cut_decomposition(graph)
    raw = {v: b for v,b in cut.items() if v>0}
    raw = min((raw, {v:1-b for v,b in raw.items()}), key=lambda w: loss(rows,w))
    score = signed_pair_count(rows,raw)
    failures = loss(rows,raw)
    old_marked = {v for v in marked if v>0}
    if failures <= allowed:
        return Result(raw, failures, "cut", repeats, parameter, len(old_marked), 0, score)
    if len(marked)>3*parameter or sum(step.reward for step in steps)>=parameter:
        raise ArithmeticError("missed cut should supply a small marked set")
    order, width = exact_order(graph,old_marked)
    if width > 40 + log_factor*s.bit_length():
        return Result(raw, failures, "width limit", repeats, parameter, len(old_marked), width, score)
    factors = [Factor(tuple(map(abs,row)), {x: int(all(b==(a<0) for a,b in zip(row,x)))
                                            for x in product((0,1),repeat=3)}) for row in rows]
    minimum, raw, actual_width = eliminate(factors,order)
    if actual_width > width or loss(rows,raw) != minimum:
        raise ArithmeticError("ternary backtrace failed its loss or width bound")
    return Result(raw, minimum, "exact", repeats, parameter, len(old_marked), actual_width, score)


def _physical_word(printed, source, decorated, mapping, raw, expected):
    canonical = lift_named_word(source,raw,decorated)
    word = {abs(name): canonical[v] ^ (name<0) for v,name in mapping.items()}
    if loss(printed,word) != expected:
        raise ArithmeticError("physical backtrace changed the old clause cost")
    return word


def construct_printed(printed, log_factor=1):
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    result = construct(source,log_factor)
    return _physical_word(printed,source,decorated,mapping,result.raw,result.failures), result


def steiner_printed_word(printed):
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    raw = steiner_block_word(source)
    return _physical_word(printed,source,decorated,mapping,raw,0)


def steiner_block_word(rows):
    """Read a coherent internal literal at each site of a 13-site Steiner block."""
    graph,repeats = signed_graph(rows)
    if repeats:
        raise ValueError("Steiner control requires distinct pairs")
    blocks = [set(b) for b in nx.biconnected_components(graph) if len(b)==13]
    owner = {}
    for i,block in enumerate(blocks):
        if graph.subgraph(block).number_of_edges()!=78 or any(v in owner for v in block):
            raise ValueError("expected disjoint complete 13-site blocks")
        owner.update(dict.fromkeys(block,i))
    raw,counts = {}, Counter()
    for row in rows:
        u,v,w = map(abs,row)
        if u in owner and owner.get(v)==owner[u]==owner.get(w):
            counts[owner[u]] += 1
            for lit in row:
                if raw.setdefault(abs(lit),int(lit>0)) != (lit>0):
                    raise ValueError("internal literal directions disagree")
    if any(counts[i]!=26 for i in range(len(blocks))):
        raise ValueError("incomplete Steiner system")
    # In the sparse boundary construction each two-block connector has one private leaf.
    for row in rows:
        for lit in row:
            raw.setdefault(abs(lit), int(lit>0))
    if loss(rows,raw):
        raise ValueError("recovered block signs do not satisfy the connectors")
    return raw


def steiner_cap_word(cells, joins, read_bits, orientations):
    """Numbered odd-block family. Each read is a true block sign, each orientation one fair bit."""
    if len(read_bits)+len(orientations)!=cells:
        raise ValueError("one resolved label or cap orientation is needed per block")
    # bits are drawn independently before the cap rotations. Every new block has one
    # upstream connector; rotating its cap realizes one requested site value for free.
    cap = {0,1,2,6,9,11}
    required = {}
    raw = {}
    outgoing = {}
    for edge in joins:
        outgoing.setdefault((edge[0]-1)//13, []).append(edge)
    for block in range(cells):
        if block < len(read_bits):
            value = read_bits[block]
            raw.update({13*block+i+1:value for i in range(13)})
        else:
            orientation = orientations[block-len(read_bits)]
            for shift in range(13):
                atom = {13*block+i+1:int((i-shift)%13 in cap)^orientation for i in range(13)}
                if block not in required or atom[required[block][0]]==required[block][1]:
                    raw.update(atom)
                    break
            else:
                raise ArithmeticError("a rotation of the six-site cap should realize either named bit")
        if block >= len(read_bits):
            for edge in outgoing.get(block, ()):
                child = (edge[1]-1)//13
                required[child] = (edge[1],1-raw[edge[0]])
    return raw
