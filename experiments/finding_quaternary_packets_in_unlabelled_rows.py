"""Recover addition packets and two-bit registers from only shuffled proper signed triples."""

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import combinations

from recovering_quaternary_addition_from_signed_packets import SignedAdditionNetwork
from sampling_a_random_clause_forest import implication_components


@dataclass(frozen=True)
class Anchor:
    gate: tuple
    parity: tuple
    low: tuple
    top: tuple


class SignedScopes:
    def __init__(self, rows):
        self.rows = tuple(tuple(row) for row in rows)
        if not self.rows:
            raise ValueError("a nonempty signed source is required")
        self.positions, self.incident = defaultdict(list), defaultdict(set)
        forbidden = defaultdict(list)
        for i, row in enumerate(self.rows):
            if len(row) != 3 or any(type(x) is not int or not x for x in row):
                raise ValueError("expected proper signed integer triples")
            scope = tuple(sorted(map(abs, row)))
            if len(set(scope)) != 3:
                raise ValueError("a gate must use three distinct sites")
            corner = sum(1 << scope.index(-lit) for lit in row if lit < 0)
            forbidden[scope].append(corner)
            self.positions[scope].append(i)
            for site in scope:
                self.incident[site].add(scope)
        self.xors, carries = {}, {}
        for scope, corners in forbidden.items():
            if len(corners) != 4 or len(set(corners)) != 4:
                raise ValueError("each gate scope needs four distinct forbidden corners")
            parities = {c.bit_count() % 2 for c in corners}
            if len(parities) == 1:
                self.xors[scope] = 1 - parities.pop()
                continue
            allowed = set(range(8)).difference(corners)
            biased = [j for j in range(3) if sum((a >> j) & 1 for a in allowed) in (1, 3)]
            if len(biased) != 1:
                raise ValueError("expected a signed AND with a unique biased output")
            bit = biased[0]
            if len({a & ~(1 << bit) for a in allowed}) != 4:
                raise ValueError("the biased site must be a function of the other two")
            carry = scope[bit]
            if carry in carries:
                raise ValueError("two nonlinear gates share a carry")
            carries[carry] = scope
        if not carries:
            raise ValueError("no addition carry was found")
        self.anchors, tops = {}, set()
        for c, gate in sorted(carries.items()):
            other = self.incident[c] - {gate}
            if len(other) != 1 or not other <= self.xors.keys():
                raise ValueError("each private carry must meet one closing XOR")
            top, = other
            if top in tops:
                raise ValueError("two carries share a closing XOR")
            tops.add(top)
            self.anchors[c] = (gate, top)
        for c, (gate, top) in self.anchors.items():
            a, b = (v for v in gate if v != c)
            partners = (self.incident[a] & self.incident[b] & self.xors.keys()) - tops
            if len(partners) != 1:
                raise ValueError("the two carry arguments need one identifiable low parity")
            parity, = partners
            out, = set(parity) - {a, b}
            self.anchors[c] = Anchor(gate, parity, (a, b, out), top)
        parities = {a.parity for a in self.anchors.values()}
        if len(parities) != len(carries):
            raise ValueError("two addition packets use the same low XOR")
        self.bridge = {}
        reserved = tops | parities
        for c, a in self.anchors.items():
            choices = {}
            for v in set(a.top)-{c}:
                other = self.incident[v]-{a.top}
                if len(other) != 1:
                    continue
                j, = other
                if j in self.xors and j not in reserved and set(j) & set(a.top) == {v}:
                    if not set(j) & set(a.low) and not set(a.top) & set(a.low):
                        choices[j] = v
            if not choices:
                raise ValueError("no private high-parity bridge for a closing XOR")
            self.bridge[c] = choices

    def bridge_components(self):
        left = {c: set(options) for c, options in self.bridge.items()}
        right = defaultdict(set)
        for c, options in left.items():
            for j in options:
                right[j].add(c)
        if len(left) != len(right):
            raise ValueError("the candidate high XORs must be in bijection with carries")
        pending = deque([(True, c) for c in left if len(left[c]) == 1]
                        + [(False, j) for j in right if len(right[j]) == 1])
        fixed = {}
        while pending:
            on_left, key = pending.popleft()
            side = left if on_left else right
            if key not in side:
                continue
            if len(side[key]) != 1:
                raise ValueError("high XOR matching has an isolated vertex")
            value, = side[key]
            c, j = (key, value) if on_left else (value, key)
            fixed[c] = j
            for other in left.pop(c)-{j}:
                right[other].remove(c)
                if len(right[other]) <= 1:
                    pending.append((False, other))
            for other in right.pop(j)-{c}:
                left[other].remove(j)
                if len(left[other]) <= 1:
                    pending.append((True, other))
        if any(len(ns) != 2 for ns in (*left.values(), *right.values())):
            raise ValueError("unforced high XORs must form alternating cycles")
        low_owners = defaultdict(set)
        for c, a in self.anchors.items():
            for v in a.low:
                low_owners[v].add(c)
        cycles = []
        remaining = set(left)
        while remaining:
            start = min(remaining)
            c, j = start, min(left[start])
            first, second = {}, {}
            while c in remaining:
                remaining.remove(c)
                first[c] = j
                second[c], = left[c]-{j}
                c, = right[j]-{c}
                j, = left[c]-{j}
            if c != start:
                raise ValueError("high XOR component did not close")
            allowed = []
            for matching in (first, second):
                owner = {scope: carry for carry, scope in matching.items()}
                for c, scope in matching.items():
                    other, = left[c]-{scope}
                    successor = owner[other]
                    out = self.anchors[c].low[2]
                    if low_owners[out] != {c, successor} or out not in self.anchors[successor].low[:2]:
                        break
                else:
                    allowed.append(matching)
            if not allowed:
                raise ValueError("neither cycle orientation places the output at its next input")
            cycles.append(allowed)
        self.cycle_options = tuple((len(options[0]), len(options)) for options in cycles)
        reciprocal = []
        for options in cycles:
            if len(options) == 1:
                fixed.update(options[0])
            elif len(options[0]) == 2:
                reciprocal.append(options)
            else:
                raise ValueError("an ambiguous bridge cycle must have two packets")
        return fixed, reciprocal

    def slots(self, carry, high_xor):
        a = self.anchors[carry]
        bridge = self.bridge[carry][high_xor]
        high = tuple(v for v in high_xor if v != bridge)
        out, = set(a.top)-{carry, bridge}
        return a.low + high + (out,)


def can_pair(slots, first, second):
    i, j = sorted((slots.index(first), slots.index(second)))
    return (i, j) == (2, 5) or (i < 2 and 3 <= j < 5)


def pairings(names, compatible):
    if not names:
        yield ()
        return
    first = names[0]
    for second in names[1:]:
        if compatible(first, second):
            rest = tuple(v for v in names[1:] if v != second)
            for others in pairings(rest, compatible):
                yield ((first, second),) + others


def alias_components(scopes):
    incident = defaultdict(set)
    for scope in scopes:
        for site in scope:
            incident[site].add(scope)
    remaining = set(scopes)
    while remaining:
        start = remaining.pop()
        found, stack = [start], [start]
        while stack:
            for v in stack.pop():
                new = incident[v] & remaining
                remaining.difference_update(new)
                found.extend(new)
                stack.extend(new)
        yield tuple(sorted(found))


def degree_two_matchings(neighbors):
    """Each feasible path has one perfect matching and each feasible cycle has two."""
    remaining = set(neighbors)
    while remaining:
        start = remaining.pop()
        component, stack = [start], [start]
        while stack:
            v = stack.pop()
            new = neighbors[v] & remaining
            remaining.difference_update(new)
            stack.extend(new)
            component.extend(new)
        if len(component) % 2 or any(not 1 <= len(neighbors[v]) <= 2 for v in component):
            raise ValueError("the remaining bare register candidates have no degree-two matching")
        endpoints = [v for v in component if len(neighbors[v]) == 1]
        first = min(endpoints or component)
        ordered = [first]
        previous, v = None, first
        while len(ordered) < len(component):
            options = neighbors[v]-{previous}
            following = min(options)
            ordered.append(following)
            previous, v = v, following
        options = [tuple(zip(ordered[::2], ordered[1::2]))]
        if not endpoints:
            options.append(tuple(zip(ordered[1::2], ordered[2::2]+[first])))
        yield options


def local_partners(source, matching, protected, clusters):
    """Partner sets in every occurrence of a bare site of this one- or two-packet region."""
    slots = {c: source.slots(c, j) for c, j in matching.items()}
    if any(len(set(row)) != 6 for row in slots.values()):
        return None
    if protected:
        for row in slots.values():
            pair = {row[2], row[5]}
            if not pair <= protected or any(not pair <= set(s) or not can_pair(s, *pair)
                                             for s in slots.values()):
                return None
    partners = {}
    for row in slots.values():
        touched = defaultdict(list)
        for v in row:
            if v in clusters:
                touched[clusters[v]].append(v)
        for (scopes, common), pair in touched.items():
            if len(pair) != 2 or not can_pair(row, *pair):
                return None
            if len(scopes) > 1 and not set(pair).intersection(common):
                return None
        bare = [v for v in row if v not in protected and v not in clusters]
        for v in bare:
            mates = {w for w in bare if w != v and can_pair(row, v, w)}
            if v in partners:
                partners[v].intersection_update(mates)
            else:
                partners[v] = mates
    return {v: {w for w in mates if v in partners[w]} for v, mates in partners.items()}


def choose_bridges(source, fixed, reciprocal):
    """Solve simultaneous register and reciprocal-bridge choices by one binary implication graph."""
    if not reciprocal:
        return 0, 0
    joins = set(fixed.values()).union(*(opts[0].values() for opts in reciprocal))
    base = joins | {s for a in source.anchors.values() for s in (a.gate, a.parity, a.top)}
    clusters = {}
    for scopes in alias_components(set(source.positions)-base):
        common = set.intersection(*(set(s) for s in scopes))
        if len(scopes) > 1 and len(common) != 2:
            raise ValueError("shared alias constraints must have one common raw pair")
        region = scopes, frozenset(common)
        clusters.update({v: region for scope in scopes for v in scope})
    clauses = []
    flags = len(reciprocal)

    def forbid(*events):
        clause = tuple(-event for event in events if event is not None)
        if not clause:
            raise ValueError("incompatible forced register choices")
        clauses.append(clause)

    regions = [((None, {c: j}),) for c, j in fixed.items()]
    for i, options in enumerate(reciprocal, 1):
        regions.append(((-i, options[0]), (i, options[1])))
    global_partners, requirements = {}, []
    for options in regions:
        protected = set()
        if len(options) == 2:
            for c in options[0][1]:
                a = source.anchors[c]
                protected.update(set(a.top)-{c})
                protected.add(a.low[2])
            if len(protected) != 6 or protected.intersection(clusters):
                raise ValueError("a reciprocal circuit requires two direct connecting registers")
        alternatives = []
        for event, matching in options:
            partners = local_partners(source, matching, protected, clusters)
            if partners is None:
                forbid(event)
            else:
                alternatives.append((event, partners))
        if not alternatives:
            raise ValueError("reciprocal region has no admissible orientation")
        sites = set(alternatives[0][1])
        if any(set(p) != sites for _, p in alternatives):
            raise ValueError("reciprocal orientations disagree on their external sites")
        for v in sites:
            mates = set().union(*(p[v] for _, p in alternatives))
            if v in global_partners:
                global_partners[v].intersection_update(mates)
            else:
                global_partners[v] = mates
        requirements.append(alternatives)
    graph = {v: {w for w in ns if v in global_partners[w]} for v, ns in global_partners.items()}
    selected = {}
    for options in degree_two_matchings(graph):
        if len(options) == 2:
            flags += 1
        for i, matching in enumerate(options):
            event = (flags if i else -flags) if len(options) == 2 else None
            for v, w in matching:
                selected[v, w] = selected[w, v] = event
    for alternatives in requirements:
        for turn, partners in alternatives:
            for v, local in partners.items():
                for w in graph[v]-local:
                    if v < w and (v, w) in selected:
                        forbid(turn, selected[v, w])
    component = implication_components(flags, clauses)
    if any(component[i] == component[-i] for i in range(1, flags+1)):
        raise ValueError("the reciprocal switches and bare pair choices are inconsistent")
    mask = sum((component[i] > component[-i]) << (i-1) for i in range(1, len(reciprocal)+1))
    return mask, len(clauses)


def recover_groups(source, matching, index):
    """Disjoint XOR alias clusters and at most six bare bits per packet footprint."""
    slots, owned, footprint = {}, {}, defaultdict(set)
    for c, j in matching.items():
        a = source.anchors[c]
        slots[c] = source.slots(c, j)
        if len(set(slots[c])) != 6:
            raise ValueError("six encoded port sites are required")
        for v in slots[c]:
            footprint[v].add(c)
        owned[c] = {a.gate, a.parity, a.top, j}
    base = set().union(*owned.values())
    if len(base) != 4*len(owned):
        raise ValueError("an arithmetic gate was assigned twice")
    extras = set(source.positions)-base
    if not extras <= source.xors.keys():
        raise ValueError("a leftover scope must encode an affine coordinate")
    registers, register_at, multiplicity = [], {}, 1

    def choose(options):
        nonlocal index, multiplicity
        if not options:
            raise ValueError("no compatible register choice at this footprint")
        index, local = divmod(index, len(options))
        multiplicity *= len(options)
        return options[local]

    def install(raw, members):
        for v in members:
            if v in register_at:
                raise ValueError("register clusters overlap")
            register_at[v] = len(registers)
        registers.append(tuple(sorted(raw)))

    for scopes in sorted(alias_components(extras)):
        members = set().union(*scopes)
        common = set.intersection(*(set(s) for s in scopes))
        touches = set().union(*(footprint[v] for v in members))
        used = {c: tuple(v for v in slots[c] if v in members) for c in touches}
        if any(len(pair) != 2 or not can_pair(slots[c], *pair) for c, pair in used.items()):
            raise ValueError("an alias cluster does not occupy one whole port per packet")
        options = []
        for pair in combinations(sorted(common), 2):
            assignment = {}
            for scope in scopes:
                alias, = set(scope)-set(pair)
                if len(footprint[alias]) != 1:
                    break
                c, = footprint[alias]
                if c in assignment or not set(used[c]) & set(pair):
                    break
                assignment[c] = scope
            else:
                if all(c in assignment or set(p) == set(pair) for c, p in used.items()):
                    options.append((pair, assignment))
        raw, ownership = choose(options)
        install(raw, members)
        for c, scope in ownership.items():
            owned[c].add(scope)
    same_packets = defaultdict(list)
    for v, packets in footprint.items():
        if v not in register_at:
            same_packets[tuple(sorted(packets))].append(v)
    for packets, names in sorted(same_packets.items()):
        if not packets or len(names) > 6:
            raise ValueError("a bare bit must have a nonempty common packet footprint")
        def compatible(a, b):
            return all(can_pair(slots[c], a, b) for c in packets)
        options = list(pairings(tuple(sorted(names)), compatible))
        for raw in choose(options):
            install(raw, raw)
    if index:
        raise IndexError("register pairing index exceeds this arithmetic decomposition")
    packets = []
    for c, scope_list in sorted(owned.items()):
        ports = tuple(register_at[v] for v in slots[c][:3])
        if len(set(ports)) != 3:
            raise ValueError("each addition needs three distinct registers")
        indices = sorted(i for scope in scope_list for i in source.positions[scope])
        packets.append((ports, tuple(source.rows[i] for i in indices)))
    return tuple(registers), tuple(packets), multiplicity


class UnlabelledAdditions(SignedAdditionNetwork):
    """A verified source decomposition, uniform named witnesses and the original ordered printer."""

    def __init__(self, rows, *, names=None, pairing_index=0, bridge_index=None):
        indices = (pairing_index,) if bridge_index is None else (pairing_index, bridge_index)
        if any(type(index) is not int or index < 0 for index in indices):
            raise ValueError("decomposition indices must be nonnegative integers")
        source = SignedScopes(rows)
        self.original_rows = source.rows
        matching, reciprocal = source.bridge_components()
        if bridge_index is None:
            bridge_index, self.selection_clauses = choose_bridges(source, matching, reciprocal)
        else:
            self.selection_clauses = None
        if bridge_index >= 1 << len(reciprocal):
            raise IndexError("bridge index outside the candidate orientations")
        for i, choices in enumerate(reciprocal):
            matching.update(choices[(bridge_index >> i) & 1])
        regs, packets, count = recover_groups(source, matching, pairing_index)
        super().__init__(regs, packets, names=names)
        self.bridge_index, self.cycle_options, self.pairing_count = bridge_index, source.cycle_options, count

    def physical_sampler(self, retained, *, tolerance=None):
        from completing_balanced_physical_witnesses import balanced_full_sampler
        if not self.count:
            raise ValueError("balanced witness completion requires a satisfiable source")
        return balanced_full_sampler(self.names, self.original_rows, retained, self.draw, tolerance=tolerance)
