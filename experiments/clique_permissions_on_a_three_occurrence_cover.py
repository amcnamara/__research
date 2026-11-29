"""Compile clique membership into positive permissions on named, fixed ternary clauses."""

from collections import defaultdict
from itertools import combinations, product

from pinned_gate_sign_cnf import zero_pad_rows
from signed_exact_cover_component_prints import mixed_print, panelize


def truth(bits, literal):
    return bits[abs(literal)] ^ (literal < 0)


class CliqueNetwork:
    """All edge products and an insertion sort of the chosen vertex bits."""

    def __init__(self, vertices, target):
        if not 1 <= target < vertices:
            raise ValueError("expected 1 <= target < vertices")
        self.vertices = vertices
        self.target = target
        self.rows = []
        self.gates = []
        self.size = vertices
        self.edges = tuple(combinations(range(1, vertices + 1), 2))
        self.edge_bits = [self._gate(a, b, False)[0] for a, b in self.edges]
        wires = list(range(1, vertices + 1))
        for end in range(1, vertices):
            for j in range(end, 0, -1):
                low, high = self._gate(wires[j - 1], wires[j], True)
                wires[j - 1], wires[j] = high, low
        self.sorted_bits = wires
        self.rows.append((wires[target - 1], wires[target], wires[target]))

    def _gate(self, a, b, compare):
        z, x, y, t = range(self.size + 1, self.size + 5)
        self.size = t
        self.rows.extend(((-a, z, x), (-b, z, y), (x, y, t)))
        high = None
        if compare:
            self.size += 1
            high = self.size
            self.rows.append((-high, z, -t))
        self.gates.append((a, b, compare))
        return z, high

    def evaluate(self, selected):
        selected = frozenset(selected)
        if not selected <= set(range(1, self.vertices + 1)):
            raise ValueError("vertex outside the host")
        bits = bytearray([0, *(int(i in selected) for i in range(1, self.vertices + 1))])
        for a, b, compare in self.gates:
            left, right = bits[a], bits[b]
            bits.extend((left & right, left & (1 - right), (1 - left) & right, left == right))
            if compare:
                bits.append(left | right)
        return bits


def cubic_rows(rows):
    """Copy six times, cycle each wire, and share a slack on three disjoint cycle edges."""
    uses = defaultdict(list)
    labels = [0]
    printed = []
    for row in rows:
        copies = [[] for _ in range(6)]
        for lit in row:
            for copy in copies:
                slot = len(labels)
                labels.append(abs(lit))
                uses[abs(lit)].append(slot)
                copy.append(slot if lit > 0 else -slot)
        printed.extend(map(tuple, copies))
    for cycle in uses.values():
        stride = len(cycle) // 3
        first_slack = len(labels)
        labels.extend([0] * stride)
        for i, slot in enumerate(cycle):
            printed.append((slot, -cycle[(i + 1) % len(cycle)], first_slack + i % stride))
    return printed, labels, {wire: slots[0] for wire, slots in uses.items()}


def best_inside(ports):
    """Opposite literals copy a valid choice. Minimize failed panel rows on an invalid one."""
    if sum(ports) == 1:
        return ports[1], ports[2], ports[0]

    def loss(inside):
        ring = [value for pair in zip(inside, ports) for value in pair]
        doubled = ring + ring
        return sum(sum(doubled[j:j + 3]) != 1 for j in range(6))

    return min(product(range(2), repeat=3), key=loss)


class PermissionHost:
    """A raw degree-eight core, its programmable site numbers, and complete witness lifts."""

    def __init__(self, vertices, target):
        self.network = CliqueNetwork(vertices, target)
        self.port_rows, self.slot_labels, slot_rep = cubic_rows(self.network.rows)
        panel_rows, self.private = panelize(self.port_rows)
        self.clauses, self.fields = mixed_print(panel_rows)
        wanted = {slot_rep[wire] for wire in self.network.edge_bits}
        site_rep = {}
        for site, label in enumerate(self.fields, 1):
            if label in wanted:
                site_rep.setdefault(label, site)
        self.permissions = tuple(site_rep[slot_rep[wire]] for wire in self.network.edge_bits)

    def lift(self, selected):
        raw = self.network.evaluate(selected)
        values = bytearray(raw[label] for label in self.slot_labels)
        for row, private in zip(self.port_rows, self.private, strict=True):
            ports = tuple(truth(values, lit) for lit in row)
            assert private[0] == len(values)
            values.extend(best_inside(ports))
        return bytearray([0, *(values[label] for label in self.fields)])

    def printed_permissions(self, edges):
        """Each graph bit selects one sign. Every unprogrammed physical clause is fixed."""
        if len(edges) != len(self.permissions) or any(e not in (0, 1) for e in edges):
            raise ValueError("expected one permission bit per edge")
        first = len(self.fields) + 1
        for site, enabled in zip(self.permissions, edges, strict=True):
            a, b, c = range(first, first + 3)
            first += 3
            yield from zero_pad_rows((a, b, c))
            yield -site, -a if enabled else a, b
