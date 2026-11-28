"""Deterministic relative counts of the native Euler triangle law with private-state pins."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

from counted_boundaries_on_a_private_clause_cycle import BITS, IDENTITY, matrix_product
from counting_subcritical_binary_updates import CyclicBinaryUpdates
from planar_cold_clause_partition import COLD
from thermal_triangle_states_on_euler_orders import TriangleStateLaw


class EulerPrivateCounter:
    def __init__(self, law, *, removed=()):
        self.states = TriangleStateLaw(law, removed=removed)
        self.probabilities = None

    def _pins(self, pins):
        pins = dict(pins or {})
        if any(type(i) is not int or not 0 <= i < self.states.size or bit not in BITS
               for i, bit in pins.items()):
            raise ValueError("expected private state indices and binary pin values")
        return pins

    def base_interval(self, pins=None):
        """Project outgoing matrix rows at pinned sites and trace the base cycle."""
        pins = self._pins(pins)
        if pins:
            matrix = IDENTITY
            for i, factor in enumerate(self.states.base):
                if i in pins:
                    factor = tuple(x if j // 2 == pins[i] else 0 for j, x in enumerate(factor))
                matrix = matrix_product(matrix, factor)
            lower = self.states.scalar * (matrix[0] + matrix[3])
        else:
            lower = self.states.base_mass()
        return lower, lower * (1 + 3*COLD) ** len(self.states.terms)

    def updates(self, pins=None):
        """Compile the literal conditional in the kernel's little-endian neighbor order."""
        pins = self._pins(pins)
        if self.probabilities is None:
            self.probabilities = []
            for i, neighbors in enumerate(self.states.neighbors):
                table = []
                for mask in range(1 << len(neighbors)):
                    values = {j: (mask >> k) & 1 for k, j in enumerate(neighbors)}
                    table.append(self.states.conditional(i, values))
                self.probabilities.append(tuple(table))
        return CyclicBinaryUpdates(self.states.neighbors, self.probabilities, pins)

    def partition_interval(self, epsilon, pins=None):
        """Bound the sum of original cold word weights under the supplied private pins."""
        epsilon = F(epsilon)
        if epsilon <= 0:
            raise ValueError("epsilon must be positive")
        pins = self._pins(pins)
        lower, upper = self.base_interval(pins)
        if upper <= (1 + epsilon) * lower:
            return lower, upper
        return self.updates(pins).partition_interval(self.states.state_mass, epsilon)


def literal_state_masses(law, removed=()):
    """Eliminate helpers by summing original printed rows, independently of the triangle law."""
    from check_affine_xor_path_evidence import direct_loss

    packets = [f.packet for f in law.transfers]
    edge_words = defaultdict(F)
    for core_bits in product(BITS, repeat=len(law.core.variables)):
        word = dict(zip(law.core.variables, core_bits))
        edge_values = tuple(tuple(word[v] for v in p.edge) for p in packets)
        edge_words[edge_values] += COLD ** direct_loss(law.core_rows, word)

    factors = []
    for i, packet in enumerate(packets):
        rows = () if i in removed else packet.rows
        entries = {}
        for a, b, left, right in product(BITS, repeat=4):
            word = dict(zip(packet.edge, (a, b))) | {packet.left: left, packet.right: right}
            entries[a, b, left, right] = sum(
                COLD ** direct_loss(rows, word | dict(zip(packet.helpers, z)))
                for z in product(BITS, repeat=len(packet.helpers))
            )
        factors.append(entries)

    masses = {}
    for states in product(BITS, repeat=len(packets)):
        adjacent = tuple(zip(states, (*states[1:], states[0])))
        masses[states] = sum(
            weight * prod(table[a, b, left, right]
                          for table, (a, b), (left, right) in zip(factors, edges, adjacent))
            for edges, weight in edge_words.items()
        )
    return masses


def regression():
    from budgeted_cuts_on_euler_clause_orders import order_marks, signed_types, triangle_law

    # The visits are an Euler circuit of the two-vertex six-parallel-edge graph.
    order = order_marks((0, 1) * 3)
    totals = dict(atoms=0, prefixes=0, block_sums=0, conditional_entries=0, generic_counts=0,
                  deleted_packet_atoms=0)
    for grouped in BITS:
        law = triangle_law(order, signed_types(order, grouped))
        counter = EulerPrivateCounter(law)
        masses = literal_state_masses(law)
        assert sum(masses.values()) == counter.states.model.full_mass()
        totals["block_sums"] += 1
        for word, mass in masses.items():
            assert counter.states.state_mass(word) == mass
        totals["atoms"] += len(masses)

        unpinned = counter.updates()
        assert unpinned.max_mean_reads < F(3, 4)
        low, high = unpinned.partition_interval(counter.states.state_mass, F(1, 8))
        assert low <= sum(masses.values()) <= high <= F(9, 8)*low
        totals["generic_counts"] += 1
        for i, neighbors in enumerate(counter.states.neighbors):
            for word in masses:
                if word[i]:
                    continue
                other = (*word[:i], 1, *word[i+1:])
                mask = sum(word[j] << k for k, j in enumerate(neighbors))
                prob = masses[other] / (masses[word] + masses[other])
                assert prob == counter.probabilities[i][mask]
                totals["conditional_entries"] += 1

        n = len(order)
        pattern = (1, 0, 1, 1, 0, 0)
        for k in range(n+1):
            pins = dict(enumerate(pattern[:k]))
            actual = sum(w for s, w in masses.items() if s[:k] == pattern[:k])
            low, high = counter.partition_interval(F(1, 100), pins)
            assert low <= actual <= high <= (1 + F(1, 100))*low
            totals["prefixes"] += 1
            if k == n-1:
                # Below the base envelope, the public adapter must fall through to the kernel.
                fine = COLD / 32
                low, high = counter.partition_interval(fine, pins)
                assert low <= actual <= high <= (1 + fine)*low
                totals["generic_counts"] += 1
            if k == n-2:
                updates = counter.updates(pins)
                assert updates.max_mean_reads < F(3, 4)
                low, high = updates.partition_interval(counter.states.state_mass, F(1, 4))
                assert low <= actual <= high <= F(5, 4)*low
                totals["generic_counts"] += 1
        removed = (1, 4)
        cut = EulerPrivateCounter(law, removed=removed)
        reduced = literal_state_masses(law, removed)
        assert all(cut.states.state_mass(s) == mass for s, mass in reduced.items())
        low, high = cut.partition_interval(F(1, 128), {0: 1})
        assert low <= sum(mass for s, mass in reduced.items() if s[0]) <= high <= F(129, 128)*low
        totals["deleted_packet_atoms"] += len(reduced)
    return totals


def promise_controls():
    import networkx as nx
    from budgeted_cuts_on_euler_clause_orders import certified_visits, order_marks, signed_types, triangle_law

    order = order_marks(certified_visits(nx.complete_bipartite_graph(6, 6)))
    rows = []
    for grouped in BITS:
        law = triangle_law(order, signed_types(order, grouped))
        counter = EulerPrivateCounter(law)
        lo, hi = counter.partition_interval(F(1, 1 << 128))
        assert hi <= (1 + F(1, 1 << 128))*lo
        # Every YES has a weight-one word. The opposite Euler signs cost 34 on 540 rows.
        if grouped:
            assert hi < F(1, 1 << (12*len(law.clauses)))
        else:
            assert lo >= 1
        rows.append(len(law.clauses))
    return rows


if __name__ == "__main__":
    print("Literal two-triangle controls", regression())
    print("Original row counts on both Euler promises", promise_controls())
