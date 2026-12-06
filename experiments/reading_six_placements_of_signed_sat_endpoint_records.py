"""Read the retained three-index endpoint law and its physical word with all mask matches withheld."""

from collections import Counter,defaultdict
from dataclasses import dataclass

import networkx as nx

from choosing_pivot_polarities_before_exterior_pairs import forest_word,parity_error
from common_index_registers_on_weighted_sat_endpoint_files import forced_register_types,joint_carrier_measures,shared_register_order
from identifying_left_queries_from_opposite_folded_banks import consistent
from observing_signed_sat_banks_on_disjoint_index_pairs import one_panel
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from reading_a_projected_sat_hole_pair_after_rank_deletion import projected_hole_pair,projected_mass_hole_pair
from reading_three_index_sat_endpoint_charts_from_numbered_clauses import embedded_fresh_measures,forced_three_colors


@dataclass
class RawTriangleRead:
    native: PackedNative
    projected: object
    colors: dict
    padding: dict
    observations: dict
    laws: dict
    anchored_carriers: int
    register_slots: tuple
    register_types: dict
    carrier_slots: dict
    extension_arms: tuple = ()

    def exterior(self,label):
        if self.extension_arms:
            if label not in self.projected.common:
                raise KeyError(label)
            edges = (e for arms,side in zip(self.extension_arms,label,strict=True) for e in arms[side])
            word = consistent(edges,sorted(self.colors))
            if word is None:
                raise ValueError("the selected two-layer label has no complete physical extension")
            return self.padding | word
        return self.padding | self.projected.common[label]

    def pivots(self,label):
        return {p:label[j]^g for p,(j,g) in self.observations.items()}


def measured_carrier_laws(groups, reference_records, anchor, colors):
    # Slots are ordered from measured permanent padding pairs within a carrier.
    # The same three actual residual color pairs measure every carrier's fresh target.
    slots = tuple(tuple((3+20*b+2*j,4+20*b+2*j) for j in range(10)) for b in (0,1))
    fresh = ((0,1),(0,2),(1,2))
    measures = {}
    for group,rows in groups.items():
        if group == anchor:
            continue
        static = tuple(dict(zip(s,records,strict=True)) for s,records in zip(slots,reference_records[group],strict=True))
        samples = Counter((a,b,h,arm) for _,a,b,h,arm,_ in rows)
        def witnessed():
            for (a,b,h,arm),weight in samples.items():
                banks = list(static)
                pair = tuple(sorted((colors[a],colors[b])))
                banks[arm] = static[arm] | {pair:(a,b,h)}
                yield banks[0],banks[1],weight
        _,children = one_panel(witnessed(),slots,fresh)
        if len(children) != 1:
            raise ValueError("a permanent forty-endpoint register has multiple child means")
        by_pair, = children.values()
        measure = (Counter(),Counter())
        for pair in fresh:
            for arm,law in enumerate(by_pair[pair]):
                for token,mass in law:
                    measure[arm][token] += mass/3
        measures[group] = measure
    return embedded_fresh_measures(measures)


def read_six_placements(native, *, alphabet, count_layers=3, matched_populations=False):
    if alphabet != 60:
        raise ValueError("the retained chart needs its registered 60-index alphabet")
    if count_layers not in (2,3) or matched_populations and count_layers != 2:
        raise ValueError("the retained count needs two or three index layers")
    graph = nx.Graph()
    graph.add_edges_from({tuple(sorted((abs(a),abs(b)))) for _,a,b in native.raw.rows})
    large = [vertices for vertices in nx.connected_components(graph) if len(vertices)>4]
    if len(large) != 1:
        raise ValueError("expected one large connected component of target pairs")
    target, = large
    join = nx.utils.UnionFind()
    records = []
    padding_pairs = {}
    patterns = {}
    calibrations = []
    for start in range(0,len(native.raw.rows),30):
        signed = {}
        touches = set()
        row = None
        for p,x,y in native.raw.rows[start:start+30]:
            a,b = sorted((abs(x),abs(y)))
            h = int((x<0) ^ (y<0))
            if a in target:
                if b not in target or row is not None:
                    raise ValueError("a star has multiple target pairs")
                row = (abs(p),a,b,h,int(p<0))
            else:
                if padding_pairs.setdefault((a,b),h) != h:
                    raise ValueError("an observed padding sign changed")
                touches.update((a,b))
                signed[a,b] = int(p<0)
        if row is None and len(touches) == 60:
            calibrations.append(tuple(sorted(signed)))
            continue
        if row is None or len(touches) != 58:
            raise ValueError("expected two target and fifty-eight padding names")
        join.union(*touches)
        pattern = tuple(sorted(signed.items()))
        records.append((row,patterns.setdefault(pattern,pattern)))
    roots = {v:min(group) for group in join.to_sets() for v in group}
    carriers = defaultdict(list)
    for row,padding in records:
        carriers[roots[padding[0][0][0]]].append((row,padding))
    groups = {}
    anchor = []
    reference_records = {}
    carrier_patterns = {g:{pattern for _,pattern in entries} for g,entries in carriers.items()}
    register_slots,references,selected_pairs,types = (),{},{},{}
    if calibrations:
        types = forced_register_types(calibrations)
        registered = {g:patterns for g,patterns in carrier_patterns.items()
                      if any(edge in types for pattern in patterns for edge,_ in pattern)}
        register_slots,references,selected_pairs = shared_register_order(registered,types)
    for group,entries in carriers.items():
        shared_names = None
        shared_pairs = None
        touched = {v for (_,x,y,_,_),_ in entries for v in (x,y)}
        for padding in carrier_patterns[group]:
            pairs = {e for e,_ in padding}
            names = {v for e in pairs for v in e}
            shared_pairs = pairs if shared_pairs is None else shared_pairs & pairs
            shared_names = names if shared_names is None else shared_names & names
        if not shared_pairs:
            raise ValueError("a carrier has no signed reference pair")
        if len(shared_names) == 57 and touched == target:
            anchor.append(group)
        reference = references.get(group,min(shared_pairs))
        orientation = {padding:dict(padding)[reference] for padding in carrier_patterns[group]}
        first = dict(entries[0][1])
        chosen = selected_pairs.get(group)
        if chosen is None:
            chosen = tuple(sorted(e for e in shared_pairs if first[e]^first[reference] == bit)[:10] for bit in (0,1))
        if any(len(arm) != 10 for arm in chosen):
            raise ValueError("ten measured permanent records are needed in each arm")
        for pattern,phase in orientation.items():
            observed = dict(pattern)
            if any(observed[e]^phase != side for side,arm in enumerate(chosen) for e in arm):
                raise ValueError("a permanent registered record changed bank")
        reference_records[group] = tuple(tuple((*e,padding_pairs[e]) for e in arm) for arm in chosen)
        groups[group] = [(p,a,b,h,s^orientation[padding],orientation[padding])
                         for (p,a,b,h,s),padding in entries]
    if len(anchor) != 1:
        raise ValueError("the fifty-seven universally cooccurring anchor names are ambiguous")
    colors = forced_three_colors(graph.subgraph(target))
    pairs_to_read = ((0,1),) if count_layers == 2 else ((0,1),(0,2),(1,2))
    if calibrations:
        if references.keys() != groups.keys()-{anchor[0]}:
            raise ValueError("a non-anchor carrier lacks a common set of twenty observed index pairs")
        anchored = {g:reference_records[g] for g in references}
        measures = joint_carrier_measures(groups,anchored,register_slots,colors,fresh=pairs_to_read)
        laws,supports,parents,fresh = embedded_fresh_measures(measures)
    else:
        if count_layers == 2:
            raise ValueError("a single-pair read needs the common forty-position register")
        laws,supports,parents,fresh = measured_carrier_laws(groups,reference_records,anchor[0],colors)
    if matched_populations:
        projected = projected_mass_hole_pair(laws,fresh)
    else:
        projected = projected_hole_pair(laws,layers=count_layers)
    back = {}
    for j,arms in enumerate(projected.banks):
        pair = tuple(map(frozenset,arms))
        back[pair],back[pair[::-1]] = (j,0),(j,1)
        for arm in pair:
            if {tuple(sorted((colors[x],colors[y]))) for x,y,_ in arm} != set(pairs_to_read):
                raise ValueError("an observed bank omits an entire index pair")
    if sorted(back[p][0] for p in fresh) != list(projected.moving):
        raise ValueError("the measured fresh carriers miss a moving bank")
    fixes = {}
    extension = tuple((set(),set()) for _ in projected.banks) if count_layers == 2 else ()
    for i,(j,rev) in parents.items():
        pos,g = back[supports[j]]
        for p,a,b,h,side,ref in groups[i]:
            fixes[p] = pos,g^rev^ref
            if extension and i == j:
                extension[pos][g^side].add((a,b,h))
    signed = [(a,-b if h else b) for (a,b),h in padding_pairs.items()]
    padding = forest_word(signed)
    if parity_error(signed,padding):
        raise ValueError("the padding pairs are inconsistent")
    return RawTriangleRead(native,projected,colors,padding,fixes,laws,len(reference_records)-1,
                           register_slots,types,selected_pairs,extension)


def six_placement_words(path, *, alphabet):
    read = read_six_placements(PackedNative(path),alphabet=alphabet)
    label = read.projected.selected
    exterior = read.exterior(label)
    pivots = read.pivots(label)
    return read,tuple(read.native.word(exterior,b,fixed_pivots=pivots) for b in (0,1))
