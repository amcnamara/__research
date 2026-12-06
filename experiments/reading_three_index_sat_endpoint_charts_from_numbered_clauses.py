"""Read a three-layer signed quotient and opposite hole counts from the numbered clause file."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations

import networkx as nx

from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from reading_a_projected_sat_hole_pair_after_rank_deletion import projected_hole_pair


def observed_groups(rows):
    pair_graph = nx.Graph()
    pairs = {}
    for _,x,y in rows:
        a,b = sorted((abs(x),abs(y)))
        pairs[a,b] = None
    pair_graph.add_edges_from(pairs)
    large = [part for part in nx.connected_components(pair_graph) if len(part)>2]
    if len(large) != 1:
        raise ValueError("expected one connected target and isolated padding pairs")
    target, = large
    union = nx.utils.UnionFind()
    records = []
    padding_signs = {}
    for start in range(0,len(rows),30):
        target_row = None
        padding = {}
        for p,x,y in rows[start:start+30]:
            a,b = sorted((abs(x),abs(y)))
            h = int((x<0) ^ (y<0))
            if a in target:
                if b not in target or target_row is not None:
                    raise ValueError("a star lacks a unique target pair")
                target_row = (a,b,h,int(p<0))
            else:
                if padding_signs.setdefault((a,b),h) != h:
                    raise ValueError("a padding pair has inconsistent relative signs")
                padding[a] = int(p<0)
        if target_row is None or len(padding) != 29:
            raise ValueError("expected one target pair and twenty-nine padding pairs")
        union.union(*padding)
        records.append((abs(rows[start][0]),target_row,padding))
    # The smallest measured padding name is a stable identifier within each group.
    roots = {key:min(part) for part in union.to_sets() for key in part}
    grouped = defaultdict(list)
    for pivot,row,padding in records:
        group = roots[next(iter(padding))]
        grouped[group].append((pivot,row,padding))
    groups,anchors = {},[]
    for group,entries in grouped.items():
        permanent = set(entries[0][2])
        covered = set()
        for _,(a,b,_,_),padding in entries:
            permanent.intersection_update(padding)
            covered.update((a,b))
        if not permanent:
            raise ValueError("no common signed bank reference in a carrier")
        if covered == target and len(permanent) == 29:
            anchors.append(group)
        ref = min(permanent)
        groups[group] = [(p,a,b,h,side^padding[ref],padding[ref])
                         for p,(a,b,h,side),padding in entries]
    if len(anchors) != 1:
        raise ValueError("the common fifty-eight-name calibration clique is ambiguous")
    return target,padding_signs,groups,anchors[0]


def forced_three_colors(graph):
    for a in sorted(graph):
        for b in sorted(w for w in graph[a] if w>a):
            for c in sorted(w for w in graph[a] if w>b and w in graph[b]):
                colors = {a:0,b:1,c:2}
                seen = defaultdict(set)
                queue = deque(colors)
                while queue:
                    v = queue.popleft()
                    for w in graph[v]:
                        seen[w].add(colors[v])
                        if w in colors:
                            if colors[w] == colors[v]:
                                raise ValueError("a residual injection constraint conflicts")
                        elif len(seen[w]) == 2:
                            colors[w] = 3-sum(seen[w])
                            queue.append(w)
                if len(colors) == len(graph):
                    return colors
    raise ValueError("no triangle forces the residual three-index partition")


def signed_layer_quotient(target,groups,anchor):
    graph = nx.Graph()
    graph.add_nodes_from(target)
    for rows in groups.values():
        graph.add_edges_from({(a,b) for _,a,b,*_ in rows})
    colors = forced_three_colors(graph)
    lift = nx.Graph()
    lift.add_nodes_from(target)
    lift_groups = set()
    for group,rows in groups.items():
        if group == anchor:
            continue
        color_pairs = {tuple(sorted((colors[a],colors[b]))) for _,a,b,*_ in rows}
        if len(color_pairs) == 1:
            continue
        if len(color_pairs) != 3:
            raise ValueError("an off-diagonal lift omits an index pair")
        lift_groups.add(group)
        for _,a,b,h,bit,_ in rows:
            value = (h,group,bit)
            if lift.has_edge(a,b) and lift[a][b]['data'] != value:
                raise ValueError("the lift has incompatible signed calibrations")
            lift.add_edge(a,b,data=value)
    if not nx.is_connected(lift):
        raise ValueError("expected a connected signed calibration lift")
    layers = [tuple(sorted(v for v in target if colors[v] == i)) for i in range(3)]
    if len({len(layer) for layer in layers}) != 1:
        raise ValueError("incomplete layers")
    names = {v:(v,0) for v in layers[0]}
    for i in (1,2):
        third = set(layers[3-i])
        inverse = {frozenset(third.intersection(lift[v])):v for v in layers[0]}
        if len(inverse) != len(layers[0]) or frozenset() in inverse:
            raise ValueError("the calibration has indistinguishable mask signatures")
        for v in layers[i]:
            neighbors = frozenset(third.intersection(lift[v]))
            base = inverse.get(neighbors)
            if base is None:
                raise ValueError("no matching open neighborhood in the third layer")
            offsets = {lift[v][w]['data'][0] ^ lift[base][w]['data'][0] for w in neighbors}
            if len(offsets) != 1:
                raise ValueError("the relative mask sign changes between calibration edges")
            names[v] = base,offsets.pop()
        if {names[v][0] for v in layers[i]} != set(layers[0]):
            raise ValueError("the recovered layer map is not a bijection")
    observed = defaultdict(set)
    for a,b,data in lift.edges(data=True):
        x,g = names[a]
        y,k = names[b]
        h,group,bit = data['data']
        if x == y:
            raise ValueError("an index calibration has an improper folded edge")
        if x > y:
            x,y,a,b = y,x,b,a
        observed[x,y,h^g^k,group,bit].add((colors[a],colors[b]))
    all_pairs = set(permutations(range(3),2))
    if any(value != all_pairs for value in observed.values()):
        raise ValueError("a normalized signed edge lacks its six ordered index realizations")
    return colors,names,lift_groups,len(observed)


def normalize(arm):
    total = sum(arm.values())
    if not total:
        raise ValueError("a measured fresh arm is empty")
    return {e:Fraction(m,total) for e,m in arm.items()}


def identify_measures(groups,skip,names):
    measures = {}
    for group,rows in groups.items():
        if group in skip:
            continue
        arms = (Counter(),Counter())
        for _,a,b,h,side,_ in rows:
            x,g = names[a]
            y,k = names[b]
            if x == y:
                raise ValueError("an observed target has coincident underlying names")
            arms[side][(*sorted((x,y)),h^g^k)] += 1
        measures[group] = arms
    return embedded_fresh_measures(measures)


def embedded_fresh_measures(measures):
    """Identify each fresh observation by strict two-arm containment in its measured bank."""
    supports = {i:tuple(map(frozenset,arms)) for i,arms in measures.items()}
    containers = {}
    for i,p in supports.items():
        containers[i] = [(j,d) for j,q in supports.items() if i != j for d in (0,1)
                         if p[0] <= q[d] and p[1] <= q[1^d]]
    maximal = {i for i,above in containers.items() if not above}
    if len(maximal) != 5:
        raise ValueError("expected five distinct maximal signed bank pairs")
    fresh,parents = {},{}
    for i in measures:
        if i in maximal:
            parents[i] = i,0
        else:
            above = [(j,d) for j,d in containers[i] if j in maximal]
            if len(above) != 1 or above[0][0] in fresh:
                raise ValueError("the two arms do not identify a distinct fresh measurement")
            j,d = above[0]
            fresh[j] = tuple(normalize(measures[i][b^d]) for b in (0,1))
            parents[i] = j,d
    if len(fresh) != 3:
        raise ValueError("expected three embedded fresh laws")
    laws = {supports[j]:fresh[j] if j in fresh else tuple(map(normalize,measures[j])) for j in maximal}
    return laws,supports,parents,{supports[j] for j in fresh}


@dataclass
class NumberedIndexRead:
    native: PackedNative
    projected: object
    names: dict
    colors: dict
    lift_edges: int
    padding_bits: dict
    observations: dict
    fresh: tuple
    laws: dict

    def exterior(self, label):
        bits = self.projected.common[label]
        return self.padding_bits | {a:bits[x]^g for a,(x,g) in self.names.items()}

    def pivots(self, label):
        # Each measured carrier exposes the bank selected by the recovered evaluation.
        return {p:label[b]^phase for p,(b,phase) in self.observations.items()}


def read_three_index_chart(native, *, alphabet):
    if alphabet != 61:
        raise ValueError("this retained reader needs the registered 61-index bound")
    target,padding,groups,anchor = observed_groups(native.raw.rows)
    colors,names,lift,lift_edges = signed_layer_quotient(target,groups,anchor)
    laws,supports,parents,fresh = identify_measures(groups,lift | {anchor},names)
    projected = projected_hole_pair(laws)
    back = {}
    for j,arms in enumerate(projected.banks):
        key = tuple(map(frozenset,arms))
        back[key] = j,0
        back[key[::-1]] = j,1
    fresh_indices = sorted(back[p][0] for p in fresh)
    if tuple(fresh_indices) != projected.moving:
        raise ValueError("the fresh laws do not measure the recovered moving triple")
    observations = {}
    for group,(parent,d) in parents.items():
        b,phase = back[supports[parent]]
        for pivot,_,_,_,_,ref in groups[group]:
            observations[pivot] = b,phase^d^ref
    padding_bits = {}
    for (a,b),h in padding.items():
        padding_bits[a],padding_bits[b] = 0,1^h
    return NumberedIndexRead(native,projected,names,colors,lift_edges,padding_bits,
                             observations,tuple(fresh_indices),laws)


def numbered_three_index_word(filename, *, alphabet):
    result = read_three_index_chart(PackedNative(filename),alphabet=alphabet)
    label = result.projected.selected
    words = tuple(result.native.word(result.exterior(label),flip,
                  fixed_pivots=result.pivots(label)) for flip in (0,1))
    return result,words
