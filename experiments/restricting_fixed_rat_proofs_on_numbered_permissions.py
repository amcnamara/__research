"""Restrict a labelled DRAT stream and route smaller matching inputs into untouched cells."""

from collections import Counter, defaultdict
from dataclasses import dataclass

from cographic_local_normals import maximum_matching
from monotone_circuits_for_adaptive_rup_clause_pools import RupPool
from monotone_predicates_in_two_use_signed_horn_regions import FALSE, TRUE, Monotone


def restricted(row, pins):
    row = frozenset(row)
    if any(-v in row for v in row) or not row.isdisjoint(pins):
        return None
    return tuple(sorted(v for v in row if -v not in pins))


def safe_pins(sites, pivots):
    """Each (z,a,b) triple is a genuine variable-switch packet. Return its chosen pad pins or None."""
    z, a, b = sites
    if z in pivots or a in pivots or (b in pivots and -b in pivots):
        return None
    return {-a} if b in pivots else {-a, -b}


def restricted_stream_circuit(fixed, switches, steps, pins):
    """Positive circuit on the surviving raw rows. Textual deletion removes one copy if present."""
    logic, base, _ = stream_conditions(fixed, switches, steps, pins)
    return logic, base


def stream_conditions(fixed, switches, steps, pins, *, witnesses=None, guard_opponents=False):
    """Return M and P_i for the projected checks M(x) AND (x_i implies P_i(x)) for all i."""
    if not steps or steps[-1][0] == "del" or steps[-1][1]:
        raise ValueError("a refutation must finish with an empty addition")
    if any(-x in pins for x in pins):
        raise ValueError("contradictory restriction")
    engine = RupPool(len(switches),[],[])
    logic = engine.logic
    initial = Counter(frozenset(c) for c in fixed)
    # Each raw spelling has two possible multiplicities, conditioned on its own edge only.
    counts = {c:[v,v] for c,v in initial.items()}
    control = {}
    for wire, pair in enumerate(switches,1):
        for bit,c in enumerate(pair):
            key = frozenset(c)
            if key in control and control[key] != wire:
                raise ValueError("two independent switches share an original clause spelling")
            control[key] = wire
            counts.setdefault(key,[0,0])[bit] += 1
    checks = []
    conditions = defaultdict(list)
    for op, row in steps:
        key = frozenset(row)
        copies = counts.setdefault(key,[0,0])
        if op == "del":
            copies[:] = [max(0,count-1) for count in copies]
            continue
        if op not in ("rup","rat"):
            raise ValueError("unknown addition kind")
        goal = restricted(row,pins)
        if goal is not None:
            deck = []
            for original,(zero,one) in counts.items():
                active = restricted(original,pins)
                if active is None or max(zero,one) == 0:
                    continue
                if zero and not one:
                    raise ValueError("projected clause still needs a complemented input")
                deck.append((active,TRUE if zero else control[original]))
            at = engine.at(goal,deck)
            if op == "rat" and row:
                pivot = row[0]
                if pivot not in goal:
                    witness = frozenset((witnesses or {}).get(pivot, ()))
                    if (-pivot not in witness or min(counts.get(witness, [0,0])) == 0
                            or restricted(witness - {-pivot}, pins) != ()):
                        raise ValueError("a lost RAT pivot needs a live opponent projecting to the goal")
                    # Its mandatory asymmetric resolvent projects to the candidate itself.
                else:
                    obligations = []
                    for other, signal in deck:
                        if -pivot not in other:
                            continue
                        resolvent = set(goal) | (set(other)-{-pivot})
                        if any(-v in resolvent for v in resolvent):
                            continue
                        if signal == TRUE:
                            obligations.append(engine.at(resolvent,deck))
                        elif guard_opponents:
                            tested = engine.at(resolvent,deck)
                            conditions[signal].append(logic.gate("or",at,tested))
                        else:
                            raise ValueError("a changing clause is a nonblocked RAT opponent")
                    at = logic.gate("or",at,logic.fold("and",obligations))
            checks.append(at)
        copies[0] += 1
        copies[1] += 1
    return logic, logic.fold("and",checks), {i:logic.fold("and",parts) for i,parts in conditions.items()}


def supported_acceptance(logic, required, prerequisites):
    """Monotone circuit deciding whether some subinput satisfies all guarded checks."""
    target = Monotone(logic.inputs)
    current = {i:i for i in range(1,logic.inputs+1)}

    def substitute(inputs):
        wires = {**inputs, FALSE:FALSE, TRUE:TRUE}
        for gate,(kind,a,b) in logic.gates.items():
            wires[gate] = target.gate(kind,wires[a],wires[b])
        return wires

    for _ in range(len(prerequisites)):
        values = substitute(current)
        current = {i:target.gate("and",v,values[prerequisites.get(i,TRUE)]) for i,v in current.items()}
    return target, substitute(current)[required]


@dataclass(frozen=True)
class MatchingRoute:
    side: int
    small: int
    kind: str
    paths: tuple
    positions: tuple
    fixed: int

    def install(self, word):
        if not 0 <= word < 1 << len(self.positions):
            raise ValueError("matrix exceeds the routed side")
        value = self.fixed
        for j, cell in enumerate(self.positions):
            value |= ((word >> j) & 1) << cell
        return value


def routes(side, small, uncovered):
    """Return a matching projection using only uncovered variable cells; other cells are constants."""
    if small < 1 or side < 2*small**2+small or not 0 <= uncovered < 1 << (side*side):
        raise ValueError("expected space for the longer routes and a legal uncovered matrix")
    names = range(side)
    graph = [set() for _ in range(2*side)]
    for i in names:
        for j in names:
            if uncovered >> (i*side+j) & 1:
                graph[i].add(side+j)
                graph[side+j].add(i)
    mates = maximum_matching(graph)
    cells = [(i,mates[i]-side) for i in names if mates[i] >= 0]
    needed = small**2
    paths, variable_index = [], 0
    if len(cells) >= needed:
        kind,variable_index = "disjoint",2
        chosen = cells[:needed]
        rows = sorted(set(names)-{i for i,_ in chosen})
        cols = sorted(set(names)-{j for _,j in chosen})
        for k,(r,c) in enumerate(chosen):
            i,j = divmod(k,small)
            paths.append((rows[i],side+cols[small+k],r,side+c,rows[small+k],side+cols[j]))
    else:
        heavy = [i for i in names if len(graph[i]) >= needed]
        transpose = len(heavy) < small
        if transpose:
            heavy = [side+j for j in names if len(graph[side+j]) >= needed]
        if len(heavy) < small:
            return None
        terminals = heavy[:small]
        kind = "columns" if transpose else "rows"
        chosen = []
        for v in terminals:
            chosen.extend(sorted(graph[v]-set(chosen))[:small])
        assert len(chosen) == needed == len(set(chosen))
        first = set(range(side,2*side) if transpose else names)
        other = set(names if transpose else range(side,2*side))
        internal = sorted(first-set(terminals))[:needed]
        ends = sorted(other-set(chosen))[:small]
        for k,slot in enumerate(chosen):
            i,j = divmod(k,small)
            paths.append((terminals[i],slot,internal[k],ends[j]))
    fixed = 0
    positions = []
    used = set()
    for path in paths:
        used.update(path)
        for j,(u,v) in enumerate(zip(path,path[1:])):
            i,c = sorted((u,v))
            cell = i*side+c-side
            if j == variable_index:
                assert uncovered >> cell & 1
                positions.append(cell)
            else:
                fixed |= 1 << cell
    free_rows = sorted(set(names)-used)
    free_cols = sorted(set(range(side,2*side))-used)
    for i,j in zip(free_rows,free_cols,strict=True):
        fixed |= 1 << (i*side+j-side)
    assert len(set(positions)) == needed and not any(fixed >> p & 1 for p in positions)
    return MatchingRoute(side,small,kind,tuple(paths),tuple(positions),fixed)
