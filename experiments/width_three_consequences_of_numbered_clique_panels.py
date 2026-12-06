"""Derive the half-clique gates by resolution from the received numbered native triples."""

from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations
from math import isqrt

from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from definitional_width_three_proofs_for_hall_row_sets import NarrowProof


@lru_cache(maxsize=1)
def public_host(n):
    return PermissionHost(n, n // 2)


def internal(literal):
    # Working variable one is a fresh constant; physical variable v uses working variable v+1.
    return literal + 1 if literal > 0 else literal - 1


class NumberedCliqueInput:
    def __init__(self, printed):
        length = len(printed)
        edges, remainder = divmod(length - 3696, 25880)
        if remainder or edges < 15:
            raise ValueError("wrong clause count for a numbered half-clique host")
        disc = isqrt(1 + 8 * edges)
        n = (disc + 1) // 2
        if n % 2 or n * (n - 1) // 2 != edges:
            raise ValueError("edge count gives no even half-clique host")
        self.host = host = public_host(n)
        self.n = n
        self.variables = len(host.fields) + 3 * edges
        self.shift = (2 * self.variables + 1).bit_length()
        self.keys = {self.pack(row) for row in printed}
        if len(self.keys) != length:
            raise ValueError("duplicate numbered clause")
        graph = []
        first = len(host.fields) + 1
        for j, output in enumerate(host.permissions):
            a = first + 3*j
            pos = self.pack((-output, -a, a+1)) in self.keys
            neg = self.pack((-output, a, a+1)) in self.keys
            if pos == neg:
                raise ValueError("invalid signed edge permission")
            graph.append(int(pos))
        if not all(self.pack(row) in self.keys for row in host.clauses):
            raise ValueError("fixed native body differs from its public numbered manifest")
        if not all(self.pack(row) in self.keys for row in host.printed_permissions(graph)):
            raise ValueError("private permission rows differ from their manifest")
        self.graph = tuple(graph)

    def pack(self, row):
        if len(row) != 3 or any(not 0 < abs(x) <= self.variables for x in row):
            raise ValueError("invalid numbered ternary")
        a, b, c = sorted(2 * abs(x) + int(x < 0) for x in row)
        return (((a << self.shift) + b) << self.shift) + c


class LiteralGateProof:
    def __init__(self, received, *, solver_factory=NarrowProof):
        self.input = received
        self.host = host = received.host
        self.solver = solver_factory(received.variables + 1)
        self.raw_lines = set()
        self.network_rows = {}
        self.copied_clause = {}
        self.equal_done = set()
        self.net_done = set()
        self.zeros = {}
        # Reconstruct the displayed inner occurrence cycles, including the actual guard addresses.
        self.copies = defaultdict(list)
        count = 18 * len(host.port_rows)
        for v, field in enumerate(host.fields[:count], 1):
            self.copies[field].append(v)
        self.equalities = {}
        self.cycles = defaultdict(list)
        ordered_cycles = []
        next_id = count + 1
        for field, ports in self.copies.items():
            if len(ports) >= 3:
                anchors = tuple(range(next_id, next_id+3))
                next_id += 3
                self.equalities[field] = anchors
                ordered_cycles.extend((field, [a, *ports[j::3]]) for j, a in enumerate(anchors))
            elif len(ports) == 2:
                ordered_cycles.append((field, ports))
        self.core_zero_start = next_id
        for field, cycle in ordered_cycles:
            for i, v in enumerate(cycle):
                self.cycles[field].append((v, cycle[(i+1) % len(cycle)], next_id))
                next_id += 1
        # The outer degree-three copy construction identifies every slot via one directed cycle.
        self.outer_uses = defaultdict(list)
        for slot, var in enumerate(host.slot_labels):
            if var:
                self.outer_uses[var].append(slot)
        self.slot_panel = {row[0]: index for index, row in enumerate(host.port_rows)
                           if index >= 6 * len(host.network.rows)}
        self.comparators = []
        self.products = {}
        self.vertex = [None, *(self.rep(v) for v in range(1, received.n+1))]
        self.build_network()

    def raw(self, literals):
        key = self.input.pack(literals)
        if key not in self.input.keys:
            raise AssertionError("an asserted physical axiom is absent from the received print")
        line = self.solver.axiom(internal(lit) for lit in literals)
        self.raw_lines.add(line)
        return line

    def table(self, scope, target):
        """Derive a short table consequence by resolving its full forbidden assignments."""
        missing = [a for a in scope if a not in set(map(abs, target))]
        def derive(extra, i):
            if i == len(missing):
                return self.raw((*target, *extra))
            v = missing[i]
            left = derive((*extra, v), i+1)
            right = derive((*extra, -v), i+1)
            return self.solver.resolve(left, right, internal(v))
        return derive((), 0)

    def zero(self, v):
        if v not in self.zeros:
            start = self.core_zero_start if v <= len(self.host.fields) else len(self.host.fields)+1
            a = v - (v-start) % 3
            self.zeros[v] = self.table((a, a+1, a+2), (-v,))
        return self.zeros[v]

    def register_equivalences(self, root, arcs):
        """Two trees of binary resolutions identify every node with the selected copy."""
        solver = self.solver
        for reverse in (False, True):
            neighbors = defaultdict(list)
            for a, b, line in arcs:
                if reverse:
                    a, b = b, a
                neighbors[a].append((b, line))
            reached = {root: None}
            stack = deque([root])
            while stack:
                a = stack.popleft()
                for b, line in neighbors[a]:
                    if b in reached:
                        continue
                    if a != root:
                        line = (solver.resolve(line, reached[a], a) if reverse
                                else solver.resolve(reached[a], line, a))
                    reached[b] = line
                    stack.append(b)
            assert len(reached) == len({root, *(v for a, b, _ in arcs for v in (a, b))})

    def field_rep(self, v):
        return internal(self.copies[v][0])

    def ensure_field(self, field):
        if field in self.equal_done:
            return
        arcs = []
        if field in self.equalities:
            scope = self.equalities[field]
            for a in scope[1:]:
                for x, y in ((scope[0], a), (a, scope[0])):
                    arcs.append((internal(x), internal(y), self.table(scope, (-x, y))))
        for a, b, g in self.cycles[field]:
            implication = self.solver.resolve(self.raw((-a, b, g)), self.zero(g), internal(g))
            arcs.append((internal(a), internal(b), implication))
        self.register_equivalences(self.field_rep(field), arcs)
        self.equal_done.add(field)

    def transport(self, line, mapping):
        """Replace occurrences by signed equivalents, retaining at most three literals."""
        solver = self.solver
        for old, new in mapping:
            if old == new or old not in solver.clause(line):
                continue
            reason = solver.facts[frozenset((-old, new))]
            line = solver.resolve(line, reason, old)
        return line

    def ring(self, panel):
        return [v for pair in zip(self.host.private[panel], self.host.port_rows[panel]) for v in pair]

    def window_row(self, panel, start, positions, negative):
        ring = self.ring(panel)
        slots = [1 + 18*panel + 3*start + j for j in range(3)]
        literals = []
        mapping = []
        for j in positions:
            field = ring[(start+j) % 6]
            sign = -1 if (field < 0) != negative else 1
            self.ensure_field(abs(field))
            physical = sign * slots[j]
            literals.append(physical)
            mapping.append((internal(physical), sign*self.field_rep(abs(field))))
        return self.transport(self.table(slots, tuple(literals)), mapping)

    def port_clause(self, panel, positions, negative):
        key = (panel, positions, negative)
        if key in self.copied_clause:
            return self.copied_clause[key]
        if negative:
            wanted = {2*j+1 for j in positions}
            start = next(j for j in (1, 3, 5) if {j, (j+2) % 6} == wanted)
            line = self.window_row(panel, start, (0, 2), True)
        else:
            context = set()
            for start in range(6):
                context.add(self.window_row(panel, start, (0, 1, 2), False))
                for pair in combinations(range(3), 2):
                    context.add(self.window_row(panel, start, pair, True))
            target = [self.field_rep(abs(v)) * (1 if v > 0 else -1)
                      for v in self.host.port_rows[panel]]
            line = self.solver.local(target, context)
        self.copied_clause[key] = line
        return line

    def rep(self, var):
        return self.field_rep(self.outer_uses[var][0])

    def ensure_network_var(self, var):
        if var in self.net_done:
            return
        cycle = self.outer_uses[var]
        arcs = [(self.field_rep(a), self.field_rep(cycle[(i+1) % len(cycle)]),
                 self.port_clause(self.slot_panel[a], (0, 1), True))
                for i, a in enumerate(cycle)]
        self.register_equivalences(self.rep(var), arcs)
        self.net_done.add(var)

    def network_clause(self, row_index, positions, negative):
        panel = 6 * row_index
        row = self.host.port_rows[panel]
        mapping = []
        target = set()
        for j in positions:
            v = abs(row[j])
            var = self.host.slot_labels[v]
            sign = -1 if (row[j] < 0) != negative else 1
            self.ensure_network_var(var)
            literal = sign * self.rep(var)
            target.add(literal)
            mapping.append((sign*self.field_rep(v), literal))
        if any(-lit in target for lit in target):
            return None
        return self.transport(self.port_clause(panel, positions, negative), mapping)

    def one_hot(self, index):
        if index not in self.network_rows:
            context = {self.network_clause(index, (0, 1, 2), False)}
            context.update(self.network_clause(index, pair, True) for pair in combinations(range(3), 2))
            self.network_rows[index] = context - {None}
        return self.network_rows[index]

    def build_network(self):
        solver = self.solver
        raw_var, start = self.input.n, 0
        for a, b, compare in self.host.network.gates:
            end = start + 3 + int(compare)
            context = set().union(*(self.one_hot(i) for i in range(start, end)))
            a, b = self.rep(a), self.rep(b)
            low = self.rep(raw_var+1)
            conjunction = {solver.local(row, context) for row in ((-low, a), (-low, b), (low, -a, -b))}
            if compare:
                high = self.rep(raw_var+5)
                disjunction = {solver.local(row, context)
                               for row in ((high, -a), (high, -b), (-high, a, b))}
                self.comparators.append((a, b, low, high, conjunction, disjunction))
            else:
                self.products[a, b] = (low, conjunction)
            raw_var += 4 + int(compare)
            start = end
        assert raw_var == self.host.network.size and start + 1 == len(self.host.network.rows)
        final = self.one_hot(start)
        self.success = self.rep(self.host.network.sorted_bits[self.input.n//2-1])
        self.solver.local((self.success,), final)
        self.forbidden = {}
        first = len(self.host.fields) + 1
        for j, ((i, k), bit) in enumerate(zip(self.host.network.edges, self.input.graph)):
            if bit:
                continue
            v = self.host.permissions[j]
            a = first + 3*j
            denied = self.raw((-v, a, a+1))
            for g in (a, a+1):
                denied = solver.resolve(denied, self.zero(g), internal(g))
            left, right = self.vertex[i], self.vertex[k]
            low, _ = self.products[left, right]
            assert internal(v) == low
            product_row = solver.facts[frozenset((low, -left, -right))]
            self.forbidden[i-1, k-1] = solver.resolve(product_row, denied, low)
