"""Certify common unordered index pairs by cooccurrences with a received sixty-name star."""

from collections import Counter,defaultdict

from observing_signed_sat_banks_on_disjoint_index_pairs import one_panel


def register_events(make_pad,menus):
    # The signed mask changes of the thirty register pairs work across all five questions.
    # At one question their two banks exchange. Balanced substitutions keep fifteen slots per bank.
    swaps = (0,1,0,0,0)
    registers = []
    for side in (0,1):
        coordinates = [(3+28*side+2*j,4+28*side+2*j) for j in range(14)]
        coordinates.append((2,59) if side else (0,1))
        conditions = [(q,side^flip) for q,flip in enumerate(swaps)]
        registers.append([make_pad(conditions,i,j) for i,j in coordinates])
    events = [(0,registers)]*6
    for (kind,q),arms in menus.items():
        if kind not in ('support','fresh'):
            continue
        def substitute(changes):
            banks = [[],[]]
            replacing = set(changes)
            for side,register in enumerate(registers):
                for j,record in enumerate(register):
                    if (side,j) in replacing:
                        banks[side].append(arms[side][j])
                    else:
                        banks[side^swaps[q]].append(record)
            if any(len(bank) != 15 for bank in banks):
                raise ValueError("a register calibration must retain fifteen records per bank")
            events.append((q,banks))
        if swaps[q]:
            for j in range(14):
                for k in (j,(j+1)%14):
                    substitute(((0,j),(1,k)))
        else:
            for side in (0,1):
                for j in range(14):
                    substitute(((side,j),))
    return events


def forced_register_types(calibrations):
    """Both ends of a pad pair can only occupy its two absent register positions."""
    frequencies = Counter(calibrations)
    best = frequencies.most_common(2)
    if len(best) < 2 or best[0][1] <= best[1][1]:
        raise ValueError("a unique repeated sixty-name register star is required")
    clique = frozenset(best[0][0])
    names = {v for pair in clique for v in pair}
    if len(clique) != 30 or len(names) != 60:
        raise ValueError("a register star has to form a clique of sixty different names")
    observed = defaultdict(set)
    for pattern in frequencies:
        present = {v for edge in pattern for v in edge}
        if len(present) != 60:
            raise ValueError("a calibration star repeated a physical endpoint")
        for edge in pattern:
            if edge not in clique:
                if names.intersection(edge):
                    raise ValueError("a calibration altered only one end of a register pair")
                observed[edge].update(present & names)
    types = {}
    for edge,neighbors in observed.items():
        missing = tuple(sorted(names-neighbors))
        if missing not in clique:
            raise ValueError("the observed cooccurrences do not force a single register pair")
        types[edge] = missing
    return types


def shared_register_order(groups,types):
    """The first returned pair fixes the orientation of a common panel on every carrier."""
    by_carrier = {}
    first = None
    common = None
    for group,patterns in groups.items():
        exposed = None
        for pattern in patterns:
            observed = {types[e]:(e,side) for e,side in pattern if e in types}
            if not observed:
                raise ValueError("a carrier received no certified register")
            if len(observed) != sum(e in types for e,_ in pattern):
                raise ValueError("one register index pair occurs twice in a star")
            exposed = observed if exposed is None else {kind:value for kind,value in exposed.items()
                                                        if kind in observed and observed[kind][0] == value[0]}
        if not exposed:
            raise ValueError("a carrier has no permanent measured register pairs")
        by_carrier[group] = exposed
        common = set(exposed) if common is None else common & exposed.keys()
        if first is None:
            first = group
    if not common:
        raise ValueError("no common register across the eight measured carriers")
    reference = min(common)
    start = by_carrier[first]
    chosen = tuple(tuple(sorted(key for key in common if start[key][1]^start[reference][1] == s)[:10])
                   for s in (0,1))
    if any(len(arm) != 10 for arm in chosen):
        raise ValueError("the same twenty disjoint register pairs are required in each carrier")
    order = {group:tuple(tuple(exposed[key][0] for key in arm) for arm in chosen)
             for group,exposed in by_carrier.items()}
    return chosen,{group:exposed[reference][0] for group,exposed in by_carrier.items()},order


def joint_carrier_measures(groups,reference_records,slots,colors,*,fresh=((0,1),(0,2),(1,2))):
    """Condition all eight weighted carriers in one call on the same forty physical index colors."""
    register_slots = tuple(tuple(('registered',a,b) for a,b in arm) for arm in slots)
    static,parents = {},{}
    for group,arms in reference_records.items():
        static[group] = tuple(dict(zip(keys,records,strict=True)) for keys,records in zip(register_slots,arms,strict=True))
        parents[group] = tuple(records[:5] for records in arms)
    def observed():
        for group in reference_records:
            samples = Counter((a,b,h,arm) for _,a,b,h,arm,_ in groups[group])
            for (a,b,h,side),weight in samples.items():
                arms = list(static[group])
                pair = tuple(sorted((colors[a],colors[b])))
                arms[side] = arms[side] | {pair:(a,b,h)}
                yield arms[0],arms[1],weight
    extensions,children = one_panel(observed(),register_slots,fresh)
    if len(extensions) != len(parents) or set(extensions) != set(parents.values()):
        raise ValueError("the received common parent signatures do not identify the measured carriers")
    measures = {}
    for group,parent in parents.items():
        alternatives = extensions[parent]
        if len(alternatives) != 1:
            raise ValueError("a retained weighted parent has more than one possible fresh law")
        child, = alternatives
        by_pair = children[child]
        measure = (Counter(),Counter())
        for pair in fresh:
            for side,law in enumerate(by_pair[pair]):
                for token,mass in law:
                    measure[side][token] += mass/len(fresh)
        measures[group] = measure
    return measures
