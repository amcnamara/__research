"""Exact minimum counts and thermal draws for measured parities on the planar SAT reference."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product

import networkx as nx

from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from contracting_clean_phases_in_buffered_planar_sat import fill_order, plane_edge_classes, quotient_labels, separator_order
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from joining_planar_sat_ground_counts_at_received_cuts import draw_index
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from marked_energy_histograms_on_buffered_sat_spins import sector_histograms


def add_min(table, syndrome, energy, ways):
    current = table.get(syndrome)
    if current is None or energy < current[0]:
        table[syndrome] = energy, ways
    elif energy == current[0]:
        table[syndrome] = energy, current[1] + ways


def combine(left, right):
    result = {}
    for a, (first, count) in left.items():
        for b, (second, ways) in right.items():
            add_min(result, a ^ b, first + second, count * ways)
    return result


UNIT = {0: (0, 1)}


def assignment_syndrome(columns, word):
    value = 0
    while word:
        bit = word & -word
        value ^= columns[bit.bit_length() - 1]
        word ^= bit
    return value


@cache
def edge_options(field, left, right, columns):
    """Enumerate every named interior once for each endpoint state, including parallel edge copies."""
    table, options = {}, {}
    for word, energy in enumerate(local_prices(field, left, right)):
        key = assignment_syndrome(columns, word)
        current = table.get(key)
        if current is None or energy < current[0]:
            options[key] = [word]
            table[key] = energy, 1
        elif energy == current[0]:
            options[key].append(word)
            table[key] = energy, current[1]+1
    return table, options


def measured_edge_tables(law, columns):
    minima, fills = [], []
    for j in range(len(law.ends)):
        first = law.n + 12*j
        field = (law.field >> first) & 4095
        tables, options = zip(*(edge_options(field, a, b, columns[first:first+12])
                                for a, b in product((0, 1), repeat=2)), strict=True)
        minima.append(tables)
        fills.append(options)
    return minima, fills


def fill_measured_interiors(model, edge_ids, old, target, floor, count, rng):
    """Backtrace the chosen sector over just the edge copies owned by this set of old sites."""
    law = model.law
    old_energy = -old.bit_count() - 4*(old & law.field).bit_count()
    syndrome = target ^ assignment_syndrome(model.columns, old)
    costs, options = [], []
    for j in edge_ids:
        u, v = law.ends[j]
        state = 2*((old >> u) & 1) + ((old >> v) & 1)
        costs.append(model.edges[j][state])
        options.append(model.options[j][state])
    prefixes = [UNIT]
    for table in costs:
        prefixes.append(combine(prefixes[-1], table))
    if prefixes[-1].get(syndrome) != (floor-old_energy, count):
        raise ArithmeticError("interior and contracted counts disagree")
    word = old
    for i in reversed(range(len(edge_ids))):
        best = prefixes[i+1][syndrome][0]
        keys, weights = [], []
        for s, (price, ways) in costs[i].items():
            pre = prefixes[i].get(syndrome ^ s)
            if pre is not None and pre[0]+price == best:
                keys.append(s)
                weights.append(pre[1]*ways)
        s = keys[draw_index(weights, rng)]
        word |= rng.choice(options[i][s]) << (law.n + 12*edge_ids[i])
        syndrome ^= s
    return word


def union_coefficients(n, groups):
    weights = Counter()
    for size in range(1, len(groups)+1):
        for selected in combinations(groups, size):
            labels = quotient_labels(n, (e for group in selected for e in group))
            weights[labels] += 1 if size % 2 else -1
    return [(labels, c) for labels, c in weights.items() if c]


def eliminate(factors, sizes, order):
    """Partition all assignments by syndrome and retain the minimum and its positive integer multiplicity."""
    factors = list(factors)
    for variable in order:
        selected = [(scope, table) for scope, table in factors if variable in scope]
        factors = [(scope, table) for scope, table in factors if variable not in scope]
        rest = tuple(sorted({v for scope, _ in selected for v in scope if v != variable}))
        bag = (variable, *rest)
        tables = [(tuple(bag.index(v) for v in scope), table) for scope, table in selected]
        reduced = {}
        for assignment in product(*(sizes[v] for v in rest)):
            totals = {}
            for bit in sizes[variable]:
                word = (bit, *assignment)
                mass = UNIT
                for positions, table in tables:
                    mass = combine(mass, table[tuple(word[p] for p in positions)])
                    if not mass:
                        break
                for s, (energy, ways) in mass.items():
                    add_min(totals, s, energy, ways)
            reduced[assignment] = totals
        factors.append((rest, reduced))
    measure = UNIT
    for scope, table in factors:
        if scope:
            raise ArithmeticError("incomplete elimination order")
        measure = combine(measure, table[()])
    return measure


class ContractedComponent:
    def __init__(self, model, component, internal, rank):
        self.model = model
        self.part = component
        self.internal = internal
        budget = 2*component.uncut + 4*len(component.ports) + 12*component.errors + 15*rank
        groups = plane_edge_classes(component.good, budget + 1)
        width = 18*(budget + 1) + component.uncut
        self.charts = []
        for labels, coefficient in union_coefficients(component.n, groups):
            graph = nx.Graph()
            graph.add_nodes_from(labels)
            graph.add_edges_from((labels[u], labels[v]) for u, v in component.ends if labels[u] != labels[v])
            order, actual = fill_order(graph)
            if actual > width:
                order, actual = fill_order(graph, separator_order(graph, width))
                if actual > 4*width+7:
                    raise ArithmeticError("invalid measured contraction width")
            self.charts.append((labels, coefficient, order))
        self.global_mask = sum(1 << v for v in component.nodes)
        self.memo = {}

    def measure(self, mask, fixed):
        part, model = self.part, self.model
        key = mask & self.global_mask, fixed & mask & self.global_mask
        if key in self.memo:
            return self.memo[key]
        mask, fixed = key
        totals = {}
        for labels, coefficient, order in self.charts:
            factors = []
            for i, vertex in enumerate(part.nodes):
                entries = {}
                for phase in (0, 1):
                    value = phase ^ ((part.shore >> i) & 1)
                    energy = -value*(1+4*((model.law.field >> vertex) & 1))
                    permitted = not ((mask >> vertex) & 1) or value == ((fixed >> vertex) & 1)
                    entries[(phase,)] = {model.columns[vertex]*value: (energy, 1)} if permitted else {}
                factors.append(((labels[i],), entries))
            for j, (u, v) in zip(self.internal, part.ends, strict=True):
                a, b = labels[u], labels[v]
                scope = tuple(sorted({a, b}))
                left, right = scope.index(a), scope.index(b)
                table = {}
                for word in product((0, 1), repeat=len(scope)):
                    uv = 2*(word[left] ^ ((part.shore >> u) & 1)) + (word[right] ^ ((part.shore >> v) & 1))
                    table[word] = model.edges[j][uv]
                factors.append((scope, table))
            measure = eliminate(factors, {i: (0, 1) for i in order}, order)
            for s, (energy, count) in measure.items():
                add_min(totals, s, energy, coefficient*count)
        if any(count <= 0 for _, count in totals.values()):
            raise ArithmeticError("a covered state has nonpositive inclusion-exclusion count")
        self.memo[key] = totals
        return totals


class MeasuredSpinMinima:
    """Closed cactus messages carrying all measured syndromes at every conditional minimum."""

    def __init__(self, law, columns, rank):
        self.law, self.columns = law, tuple(columns)
        if len(columns) != law.N or any(x < 0 or x.bit_length() > rank for x in columns):
            raise ValueError("incorrect logical syndrome columns")
        self.edges, self.options = measured_edge_tables(law, self.columns)

        join = law.join
        self.order, width = fill_order(join.tree)
        if width > 2:
            raise ValueError("the received piece interface exceeds width two")
        self.sizes, self.ports, self.components = {}, [], []
        owner = {}
        for i, (piece, inner) in enumerate(zip(join.pieces, join.internal, strict=True)):
            ports = sorted(piece.port_index)
            self.ports.append(ports)
            self.sizes[i] = range(1 << len(ports))
            local = []
            for part in getattr(piece, "components", (piece,)):
                members = set(part.nodes)
                original = [j for j in inner if law.ends[j][0] in members]
                local.append(ContractedComponent(self, part, original, rank))
                owner.update(dict.fromkeys(members, i))
            self.components.append(local)
        self.contacts = []
        for j, (u, v) in enumerate(law.ends):
            a, b = owner[u], owner[v]
            if a != b:
                i, k = self.ports[a].index(u), self.ports[b].index(v)
                table = {(s,t): self.edges[j][2*((s >> i) & 1)+((t >> k) & 1)]
                         for s, t in product(self.sizes[a], self.sizes[b])}
                self.contacts.append(((a, b), table))

    def measure(self, mask=0, fixed=0):
        fixed &= mask
        factors = self.contacts.copy()
        for i, components in enumerate(self.components):
            ports = self.ports[i]
            port_mask = sum(1 << v for v in ports)
            table = {}
            for state in self.sizes[i]:
                bits = sum(((state >> j) & 1) << v for j, v in enumerate(ports))
                mass = {}
                if not (bits ^ fixed) & mask & port_mask:
                    mass = UNIT
                    for component in components:
                        mass = combine(mass, component.measure(mask | port_mask, fixed | bits))
                table[(state,)] = mass
            factors.append(((i,), table))
        return eliminate(factors, self.sizes, self.order)

    def ground_word(self, target, floor, count, rng):
        old, mask = 0, 0
        for v in range(self.law.n):
            bit = 1 << v
            mask |= bit
            zero = self.measure(mask, old).get(target)
            ways = zero[1] if zero and zero[0] == floor else 0
            if not 0 <= ways <= count:
                raise ArithmeticError("inconsistent measured prefix mass")
            if rng.randrange(count) >= ways:
                old |= bit
                count -= ways
            else:
                count = ways
        return fill_measured_interiors(self, range(len(self.law.ends)), old, target, floor, count, rng)


class ConditionalCyclicReference:
    """Condition an acquired ordinary reference on XORs of original exterior names."""

    def __init__(self, reader, pins, observations, *, weight=None):
        frame = reader.read_pins(pins)
        ref = reader.condition(frame) if weight is None else reader.condition(frame, weight)
        self.ref = ref
        self.fiber = NamedParityFiber(reader.native, ref, observations)
        self.law = ref.spins
        self.minima = None
        if self.fiber.logical:
            self.minima = self.make_minima()
            self.floor, self.g = self.minima.measure()[self.fiber.target]
        else:
            self.floor, self.g = self.law.floor, self.law.g

    def make_minima(self):
        return MeasuredSpinMinima(self.law, self.fiber.columns, len(self.fiber.logical))

    def ground_logical(self, rng):
        if self.minima is None:
            return self.law.ground_word(rng)
        return self.minima.ground_word(self.fiber.target, self.floor, self.g, rng)

    def logical_draw(self, rng):
        q = self.law.q
        ground = self.g*q.denominator
        total = ground + self.fiber.logical_count*q.numerator
        while True:
            if rng.randrange(total) < ground:
                return self.ground_logical(rng)
            word = self.fiber.uniform_logical(rng)
            gap = self.law.energy(word)-self.floor
            if gap < 0:
                raise ArithmeticError("sector word below its computed minimum")
            if gap and rng.randrange(q.denominator**(gap-1)) < q.numerator**(gap-1):
                return word

    def draw(self, rng):
        return self.fiber.lift(self.logical_draw(rng), rng)

    def relative_partition(self, epsilon):
        epsilon = Fraction(epsilon)
        if not 0 < epsilon < 1:
            raise ValueError("relative precision must lie between zero and one")
        q = self.law.q
        scale = self.fiber.lift_count * self.ref.weight**(self.ref.loss_shift+self.ref.repeats*self.floor)
        if self.fiber.logical_count*q <= epsilon*self.g:
            return scale*self.g
        histograms, _ = sector_histograms(self.law, self.fiber.columns, len(self.fiber.logical))
        total = sum(count*q**(energy-self.floor)
                    for energy, count in histograms[self.fiber.target].items())
        return scale*total


def draw_numbered_at_parities(printed, pins, observations, rng):
    reader = NumberedCyclicSAT(printed)
    conditional = ConditionalCyclicReference(reader, pins, observations)
    return reader.native.complete(conditional.draw(rng))
