"""Join measured native SAT energy minima using the attainable affine states of each signed cut."""

from dataclasses import dataclass
from itertools import product

from canceling_unobserved_star_components_in_activity_polynomials import indices
from conditioned_cyclic_planar_sat_spin_words import (
    ConditionalCyclicReference, ContractedComponent, add_min, assignment_syndrome,
    fill_measured_interiors, measured_edge_tables,
)
from contracting_clean_phases_in_buffered_planar_sat import fill_order
from joining_planar_sat_ground_counts_at_received_cuts import draw_index
from readout_frontier import basis_insert


def in_span(vector, basis):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            return False
        vector ^= basis[pivot]
    return True


def interior_sites(law, edge):
    return 4095 << (law.n + 12*edge)


@dataclass(eq=False)
class Message:
    scope: tuple
    sites: int
    table: dict
    operation: str
    data: tuple


class LocalMeasuredMinima:
    """One requested affine sector on the elimination tree of the received piece graph."""

    def __init__(self, law, columns, target):
        self.law = law
        self.columns = tuple(columns)
        if len(columns) != law.N or target < 0 or any(v < 0 for v in columns):
            raise ValueError("invalid measured columns or target")
        self.target = target
        self.all_sites = (1 << law.N) - 1
        self.bases = {}
        if not in_span(target, self.basis(self.all_sites)):
            raise ValueError("the target lies outside the logical image")
        self.rank = len(self.basis(self.all_sites))
        self.local_ranks = []
        self.cut_dimensions = []
        self.port_solves = 0
        self.products_tested = 0
        self.retained_entries = 0
        self.components = []
        self.edges, self.options = measured_edge_tables(law, self.columns)
        join = law.join
        self.ports = [tuple(sorted(p.port_index)) for p in join.pieces]
        self.sizes = [range(1 << len(ports)) for ports in self.ports]
        order, self.width = fill_order(join.tree)
        if self.width > 2:
            raise ValueError("the acquired piece graph exceeds width two")
        factors = []
        owner = {}
        for i, (piece, internal) in enumerate(zip(join.pieces, join.internal, strict=True)):
            for part in getattr(piece, "components", (piece,)):
                members = set(part.nodes)
                edges = tuple(j for j in internal if law.ends[j][0] in members)
                factors.append(self.component(i, part, edges))
                owner.update(dict.fromkeys(members, i))
        for j, (u, v) in enumerate(law.ends):
            if owner[u] != owner[v]:
                factors.append(self.seam(j, u, v, owner))
        if sum(f.sites.bit_count() for f in factors) != law.N:
            raise ArithmeticError("the leaves must own every logical site once")
        for vertex in order:
            touching = [f for f in factors if vertex in f.scope]
            factors = [f for f in factors if vertex not in f.scope]
            current = touching[0]
            for right in touching[1:]:
                current = self.join(current, right)
            factors.append(self.forget(current, vertex))
        current = factors[0]
        for factor in factors[1:]:
            current = self.join(current, factor)
        self.root = current
        if current.scope or current.sites != self.all_sites or set(self.measure()) != {target}:
            raise ArithmeticError("the closed measured state or its support is incomplete")

    def basis(self, sites):
        if sites not in self.bases:
            result = {}
            for i in indices(sites):
                basis_insert(result, self.columns[i])
            self.bases[sites] = result
        return self.bases[sites]

    def message(self, scope, sites, table, operation, data):
        outside = self.basis(self.all_sites ^ sites)
        dimension = len(self.basis(sites)) + len(outside) - self.rank
        self.cut_dimensions.append(dimension)
        clipped = {state: {s: term for s, term in values.items()
                           if in_span(self.target ^ s, outside)}
                   for state, values in table.items()}
        if any(len(values) > 1 << dimension for values in clipped.values()):
            raise ArithmeticError("too many distinct syndromes on an affine cut")
        self.retained_entries += sum(map(len, clipped.values()))
        return Message(scope, sites, clipped, operation, data)

    def component(self, piece, part, edges):
        old_mask = sum(1 << v for v in part.nodes)
        sites = old_mask | sum(interior_sites(self.law, j) for j in edges)
        ports = self.ports[piece]
        port_mask = sum(1 << v for v in ports) & old_mask
        rank = len(self.basis(sites & ~port_mask))
        self.local_ranks.append(rank)
        component = ContractedComponent(self, part, edges, rank)
        self.components.append(component)
        words = [sum(((state >> bit) & 1) << v for bit, v in enumerate(ports)) & port_mask
                 for state in self.sizes[piece]]
        table = {(state,): component.measure(port_mask, word) for state, word in enumerate(words)}
        self.port_solves += len(component.memo)
        return self.message((piece,), sites, table, "component", (component, port_mask, words))

    def seam(self, edge, u, v, owner):
        a, b = owner[u], owner[v]
        left, right = self.ports[a].index(u), self.ports[b].index(v)
        sites = interior_sites(self.law, edge)
        self.local_ranks.append(len(self.basis(sites)))
        table = {(s, t): self.edges[edge][2*((s >> left) & 1) + ((t >> right) & 1)]
                 for s, t in product(self.sizes[a], self.sizes[b])}
        return self.message((a, b), sites, table, "seam", (edge, left, right))

    def join(self, left, right):
        if left.sites & right.sites:
            raise ArithmeticError("two factors own the same logical spin")
        sites = left.sites | right.sites
        scope = tuple(sorted(set(left.scope) | set(right.scope)))
        if len(scope) > self.width + 1:
            raise ArithmeticError("the chosen factor product exceeds the acquired bag")
        lpos = [scope.index(v) for v in left.scope]
        rpos = [scope.index(v) for v in right.scope]
        outside = self.basis(self.all_sites ^ sites)
        table = {}
        for state in product(*(self.sizes[v] for v in scope)):
            lm = left.table[tuple(state[i] for i in lpos)]
            rm = right.table[tuple(state[i] for i in rpos)]
            values = {}
            self.products_tested += len(lm)*len(rm)
            for s, (le, lc) in lm.items():
                for t, (re, rc) in rm.items():
                    if in_span(self.target ^ s ^ t, outside):
                        add_min(values, s ^ t, le+re, lc*rc)
            table[state] = values
        return self.message(scope, sites, table, "join", (left, right, lpos, rpos))

    def forget(self, child, vertex):
        position = child.scope.index(vertex)
        scope = tuple(v for v in child.scope if v != vertex)
        table = {}
        for full, values in child.table.items():
            boundary = full[:position] + full[position+1:]
            reduced = table.setdefault(boundary, {})
            for syndrome, (energy, count) in values.items():
                add_min(reduced, syndrome, energy, count)
        return self.message(scope, child.sites, table, "forget", (child, vertex, position))

    def measure(self):
        return self.root.table[()]

    def draw_component(self, node, state, syndrome, energy, count, rng):
        component, mask, words = node.data
        old = words[state[0]]
        for v in component.part.nodes:
            bit = 1 << v
            if mask & bit:
                continue
            mask |= bit
            zero = component.measure(mask, old).get(syndrome)
            ways = zero[1] if zero and zero[0] == energy else 0
            if not 0 <= ways <= count:
                raise ArithmeticError("inconsistent measured component prefix")
            if rng.randrange(count) >= ways:
                old |= bit
                count -= ways
            else:
                count = ways
        return fill_measured_interiors(self, component.internal, old, syndrome, energy, count, rng)

    def ground_word(self, target, floor, count, rng):
        if target != self.target or self.measure().get(target) != (floor, count):
            raise ValueError("incorrect requested ground sector")
        word = 0
        jobs = [(self.root, (), target)]
        while jobs:
            node, state, s = jobs.pop()
            energy, multiplicity = node.table[state][s]
            if node.operation == "component":
                word |= self.draw_component(node, state, s, energy, multiplicity, rng)
            elif node.operation == "seam":
                edge, left, right = node.data
                uv = 2*((state[0] >> left) & 1) + ((state[1] >> right) & 1)
                word |= rng.choice(self.options[edge][uv][s]) << (self.law.n + 12*edge)
            else:
                choices, weights = [], []
                if node.operation == "forget":
                    child, v, pos = node.data
                    for value in self.sizes[v]:
                        full = state[:pos] + (value,) + state[pos:]
                        term = child.table[full].get(s)
                        if term and term[0] == energy:
                            choices.append([(child, full, s)])
                            weights.append(term[1])
                else:
                    left, right, lpos, rpos = node.data
                    ls, rs = tuple(state[i] for i in lpos), tuple(state[i] for i in rpos)
                    for a, (le, lc) in left.table[ls].items():
                        partner = right.table[rs].get(s ^ a)
                        if partner and le + partner[0] == energy:
                            choices.append([(left, ls, a), (right, rs, s ^ a)])
                            weights.append(lc*partner[1])
                if sum(weights) != multiplicity:
                    raise ArithmeticError("the measured traceback has the wrong multiplicity")
                jobs.extend(choices[draw_index(weights, rng)])
        if self.law.energy(word) != floor or assignment_syndrome(self.columns, word) != target:
            raise ArithmeticError("the sampled logical ground has the wrong energy or syndrome")
        return word


class LocallyMeasuredReference(ConditionalCyclicReference):
    """Use the received pins and physical XOR rows to draw at the original measured temperature."""
    def make_minima(self):
        return LocalMeasuredMinima(self.law, self.fiber.columns, self.fiber.target)
