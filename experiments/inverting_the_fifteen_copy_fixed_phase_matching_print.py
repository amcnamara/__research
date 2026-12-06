"""Recover the matching hypergraph and extend a selection using only the numbered SAT clauses."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from functools import cache
from itertools import product

import numpy as np
from networkx.utils import UnionFind

from five_use_sat_with_the_received_majority_rainbow_gauge import fixed_block
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import block_word
from two_point_clause_roles_on_the_received_signed_sat_prism import majority_gauge


def incidence(rows, names):
    positions = {v: i for i, v in enumerate(names)}
    neighbors = [[] for _ in range(len(names)+len(rows))]
    for i, row in enumerate(rows,len(names)):
        for lit in row:
            j = positions[abs(lit)]
            neg = int(lit < 0)
            neighbors[i].append((j,neg))
            neighbors[j].append((i,neg))
    # Index zero is an empty neighbor. Six unsigned shorts distinguish an old
    # color and a sorted signed multiset of at most five neighbors exactly.
    ids = np.zeros((len(neighbors),5),dtype=np.int32)
    signs = np.zeros_like(ids,dtype=np.uint16)
    for i, adjacent in enumerate(neighbors):
        for k,(j,s) in enumerate(adjacent):
            ids[i,k],signs[i,k] = j+1,s
    return ids,signs


def signatures(graph, colors):
    ids, signs = graph
    extended = np.r_[np.uint16(0),2*(colors+1)]
    keys = np.empty((len(colors),6),dtype=">u2")
    keys[:,0] = colors
    keys[:,1:] = np.sort(extended[ids]+signs,axis=1)
    return keys.view("V12").ravel()


@cache
def template_colors(arity):
    block = fixed_block(arity)
    names = range(1,len(block.phases)+1)
    graph = incidence(block.rows,names)
    colors = np.array([1]*len(names) + [0]*len(block.rows),dtype=np.uint16)
    rounds = []
    previous = 2
    while previous < len(colors):
        shapes = signatures(graph,colors)
        codes, ids = np.unique(shapes,return_inverse=True)
        if len(codes)<=previous:
            raise ValueError("signed refinement did not distinguish the local names")
        rounds.append(codes)
        colors = ids.astype(np.uint16)
        previous = len(codes)
    return rounds, colors[:len(names)]


def local_map(arity, rows):
    template = fixed_block(arity)
    names = sorted({abs(lit) for row in rows for lit in row})
    if len(names)!=len(template.phases) or len(rows)!=len(template.rows):
        raise ValueError("unrecognized reduced SAT block")
    graph = incidence(rows,names)
    colors = np.array([1]*len(names) + [0]*len(rows),dtype=np.uint16)
    rounds, local = template_colors(arity)
    for codes in rounds:
        shapes = signatures(graph,colors)
        ids = np.searchsorted(codes,shapes)
        if np.any(ids==len(codes)) or not np.array_equal(codes[ids],shapes):
            raise ValueError("an unrecognized signed neighborhood reached the local template")
        colors = ids.astype(np.uint16)
    by_color = dict(zip(colors,names))
    mapping = tuple(by_color[x] for x in local)
    # Certify all signed literal sets after refinement.
    expected = {frozenset(mapping[abs(lit)-1]*(1 if lit>0 else -1) for lit in r) for r in template.rows}
    if len(expected)!=len(rows) or expected!={frozenset(row) for row in rows}:
        raise ValueError("the local color correspondence changed a clause")
    return mapping


def three_copy_levels(padding_contacts):
    """Each connected old chart has fifteen copy names, with at least one valid three-coloring."""
    color = {}
    groups = UnionFind(padding_contacts)
    for u, neighbors in padding_contacts.items():
        groups.union(u,*neighbors)
    for group in groups.to_sets():
        if len(group)!=15:
            raise ValueError("expected fifteen reduced copies for each connected old component")
        def fill():
            available = group-color.keys()
            if not available:
                return True
            def priority(v):
                return len({color[w] for w in padding_contacts[v] if w in color}),len(padding_contacts[v]),v
            v = max(available,key=priority)
            forbidden = {color[w] for w in padding_contacts[v] if w in color}
            for k in range(3):
                if k not in forbidden:
                    color[v] = k
                    if fill():
                        return True
                    del color[v]
            return False
        if not fill():
            raise ValueError("padding rows have incompatible copy levels")
    return color


@dataclass
class RecoveredPrint:
    gauge: dict
    scopes: dict
    shores: dict
    pieces: list

    def extend(self, selected):
        normalized = {}
        price = 0
        for element, level, mapping in self.pieces:
            roles = tuple(selected[v] for v in self.scopes[element])
            bits, disabled = block_word(roles,level)
            price += len(disabled)
            for site, bit in zip(mapping,bits,strict=True):
                if normalized.setdefault(site, bit)!=bit:
                    raise ValueError("incompatible recovered boundary words")
        return {v:b^self.gauge[v] for v,b in normalized.items()},price


def recovered_print(received):
    gauge = majority_gauge(received)
    rows = tuple(tuple(-x if gauge[abs(x)] else x for x in row) for row in received)
    copies = UnionFind(gauge)
    for row in rows:
        if min(row)<0:
            copies.union(*(abs(x) for x in row))
    core = UnionFind()
    work, pads = [], []
    for row in rows:
        ids = {copies[abs(x)] for x in row}
        if len(ids)==1:
            work.append(row)
        elif len(ids)==3 and min(row)>0:
            pads.append(row)
        else:
            raise ValueError("unexpected row across the recovered copies")
    counts = Counter(x for row in work for x in row)
    banks = {v for v in gauge if counts[v]==counts[-v]==2}
    by_core = defaultdict(list)
    for row in work:
        private = [abs(x) for x in row if abs(x) not in banks]
        if len(private)<2:
            raise ValueError("an old block row needs two private names")
        core.union(*private)
    for row in work:
        key = core[next(abs(x) for x in row if abs(x) not in banks)]
        by_core[key].append(row)
    elements = UnionFind(by_core)
    contacts = defaultdict(set)
    for row in pads:
        if not any(x in banks for x in row):
            elements.union(*(core[x] for x in row))
        copies_here = [copies[x] for x in row]
        for c in copies_here:
            contacts[c].update(other for other in copies_here if c!=other)
    levels = three_copy_levels(contacts)
    ends = defaultdict(list)
    pieces = []
    arities = {}
    arity_by_size = {len(fixed_block(d).rows): d for d in (1,2,3)}
    for key, local_rows in by_core.items():
        d = arity_by_size[len(local_rows)]
        mapping = local_map(d,local_rows)
        element = elements[key]
        if arities.setdefault(element,d)!=d:
            raise ValueError("incompatible arities across repeated element blocks")
        pieces.append((element,levels[copies[key]],mapping))
        for j in range(d):
            start = 3**d+12*j
            for h,p in enumerate(mapping[start:start+12]):
                ends[p].append(((element,j),h//6,h%6))
    positions = UnionFind()
    next_element = {}
    if ends.keys()!=banks:
        raise ValueError("recovered site counts and template banks disagree")
    for pair in ends.values():
        if len(pair)!=2:
            raise ValueError("expected two work blocks per bank site")
        (target,side0,t0),(source,side1,t1)=sorted(pair,key=lambda a:a[1])
        if (side0,side1)!=(0,1) or t0!=t1 or next_element.setdefault(source,target)!=target:
            raise ValueError("the indexed bank sides do not meet")
        positions.union(source,target)
    # The two bank sides encode a cyclic order on the three incidences of each triple.
    neighbors = defaultdict(list)
    for items in positions.to_sets():
        if len(items)!=3 or len({e for e,_ in items})!=3:
            raise ValueError("recovered matching variable has the wrong incidence count")
        for item in items:
            u, v = item[0], next_element[item][0]
            neighbors[u].append((v,1))
            neighbors[v].append((u,-1))
    shore = {}
    for root in arities:
        if root in shore:
            continue
        shore[root] = 0
        todo = [root]
        while todo:
            u = todo.pop()
            for v,step in neighbors[u]:
                color = (shore[u]+step)%3
                if v in shore:
                    if shore[v]!=color:
                        raise ValueError("inconsistent cyclic shore labels")
                else:
                    shore[v] = color
                    todo.append(v)
    scopes = {e:tuple(positions[e,j] for j in range(d)) for e,d in arities.items()}
    return RecoveredPrint(gauge,scopes,shore,pieces)


def small_or_binary_selection(scopes):
    variables = sorted(set(x for row in scopes.values() for x in row))
    if len(variables)<=8:
        def cost(b):
            return sum((1 if len(row)==1 else 2)*abs(sum(b[x] for x in row)-1)
                       for row in scopes.values())
        return min((dict(zip(variables,word)) for word in product((0,1),repeat=len(variables))),key=cost)
    # Propagate exact-one units and selected triples before testing the
    # remaining binary graph. Every deduction preserves all perfect covers.
    incident = defaultdict(list)
    for e,row in scopes.items():
        for x in row:
            incident[x].append(e)
    values = {}
    pending = deque(scopes)
    while pending:
        row = scopes[pending.popleft()]
        unknown = [x for x in row if x not in values]
        chosen = sum(values.get(x,0) for x in row)
        if chosen>1 or (not unknown and not chosen):
            return None
        if chosen or len(unknown)==1:
            for x in unknown:
                values[x] = 1-chosen
                pending.extend(incident[x])
    graph = defaultdict(list)
    for row in scopes.values():
        unknown = [x for x in row if x not in values]
        if len(unknown)>2:
            return None
        if unknown:
            u,v = unknown
            graph[u].append(v)
            graph[v].append(u)
    for root in variables:
        if root in values:
            continue
        values[root] = 1
        todo = [root]
        while todo:
            x = todo.pop()
            for y in graph[x]:
                if y not in values:
                    values[y] = 1-values[x]
                    todo.append(y)
                elif values[y]==values[x]:
                    return None
    return values


def low_loss_word(data):
    chart = recovered_print(data)
    edges = defaultdict(set)
    for e,row in chart.scopes.items():
        for x in row:
            edges[x].add(e)
    weight = {e:1 if len(r)==1 else 2 for e,r in chart.scopes.items()}
    used = set()
    choice = {}
    for x in sorted(edges,key=lambda x:(-sum(weight[e] for e in edges[x]),x)):
        choice[x] = int(not edges[x].intersection(used))
        if choice[x]:
            used.update(edges[x])
    def price(candidate):
        return sum(weight[e]*abs(sum(candidate[x] for x in r)-1) for e,r in chart.scopes.items())
    algebraic = small_or_binary_selection(chart.scopes)
    if algebraic is not None and price(algebraic)<price(choice):
        choice=algebraic
    word, total = chart.extend(choice)
    if sum(not any(word[abs(x)] ^ (x<0) for x in row) for row in data)!=total:
        raise ValueError("the returned word does not match its derived price")
    return chart, choice, word, total
