"""Minimum row schedules and full native proposals on switched cubic private-leaf graphs."""

from collections import Counter

import networkx as nx

from heralded_parity_queries import walsh
from native_sampling_after_summing_private_leaves import PrivateLeafLaw
from passive_packet_perfect_sample import weighted_index


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


class CubicRowCover:
    """Public row geometry. Mask order is sorted core names, then one leaf per printed row."""

    def __init__(self, clauses):
        self.clauses = tuple(tuple(row) for row in clauses)
        counts = Counter(abs(lit) for row in self.clauses for lit in row)
        if not counts or 0 in counts or any(d not in (1, 3) for d in counts.values()):
            raise ValueError("expected occurrence counts one and three on a nonempty source")
        cores = sorted(v for v, d in counts.items() if d == 3)
        leaves, endpoints = [], []
        for row in self.clauses:
            if len(row) != 3 or len({abs(x) for x in row}) != 3:
                raise ValueError("every signed row must have three different sites")
            row_leaves = [abs(x) for x in row if counts[abs(x)] == 1]
            if len(row_leaves) != 1:
                raise ValueError("every row must have one private leaf")
            leaves.extend(row_leaves)
            endpoints.append(tuple(abs(x) for x in row if counts[abs(x)] == 3))
        self.n, self.m = len(cores), len(leaves)
        self.names = tuple(cores+leaves)
        positions = {v: j for j, v in enumerate(self.names)}
        self.edges = tuple(tuple(positions[v] for v in edge) for edge in endpoints)
        graph = nx.Graph(self.edges)
        if graph.number_of_edges() != self.m or not nx.is_connected(graph):
            raise ValueError("the core graph must be connected and simple")
        self.scopes = tuple(tuple(positions[abs(x)] for x in row) for row in self.clauses)
        self.core_mask = (1 << self.n)-1
        self.endpoint_masks = tuple((1 << u) | (1 << v) for u, v in self.edges)
        self.reference = tuple(sum((lit < 0) << j for j, lit in enumerate(row))
                               for row in self.clauses)
        self.incident = [[] for _ in cores]
        self.edge_id = {}
        for e, (u, v) in enumerate(self.edges):
            self.incident[u].append(e)
            self.incident[v].append(e)
            self.edge_id[min(u, v), max(u, v)] = e

    def residual(self, mask):
        if not 0 <= mask < 1 << len(self.names):
            raise ValueError("Walsh mask outside the source")
        forced = mask >> self.n
        marked = mask & self.core_mask
        for e in set_bits(forced):
            marked &= ~self.endpoint_masks[e]
        return forced, marked

    def extra_rows(self, marked):
        if not marked:
            return ()
        graph = nx.Graph()
        graph.add_nodes_from(set_bits(marked))
        for u in set_bits(marked):
            for e in self.incident[u]:
                a, b = self.edges[e]
                if a == u and marked >> b & 1:
                    graph.add_edge(a, b)
        matched = nx.max_weight_matching(graph, maxcardinality=True)
        added = []
        for u, v in matched:
            added.append(self.edge_id[min(u, v), max(u, v)])
            marked &= ~((1 << u) | (1 << v))
        added.extend(self.incident[u][0] for u in set_bits(marked))
        return tuple(sorted(added))

    def schedule(self, mask):
        forced, marked = self.residual(mask)
        bank = sorted([*set_bits(forced), *self.extra_rows(marked)])
        pending = mask
        schedule = []
        for e in bank:
            character = 0
            for pos, site in enumerate(self.scopes[e]):
                if pending >> site & 1:
                    character |= 1 << pos
                    pending ^= 1 << site
            schedule.append((e, character))
        assert pending == 0
        return tuple(schedule)

    def switched_rows(self, switch):
        return tuple(tuple(-lit if switch >> j & 1 else lit for lit, j in zip(row, scope))
                     for row, scope in zip(self.clauses, self.scopes))

    def translate(self, word, switch):
        result = word.copy()
        for j in set_bits(switch):
            result[self.names[j]] ^= 1
        return result

    def recover(self, backend, cap, rng, *, one_trial=False):
        """Uniform mask preparation, compute/erase the public schedule, then one query per slot."""
        if not 0 <= cap <= self.m:
            raise ValueError("row budget outside the print")
        if not backend.prepare_schedules(len(self.names), cap, self.schedule, rng, one_trial):
            return 0
        for j in range(cap):
            backend.indexed_row(j, self.reference)
        return backend.erase_schedules_and_measure(rng)

    def sample(self, law, backend, cap, rng, *, one_trial=False):
        if law.clauses != self.clauses:
            raise ValueError("the native reference law must use the same ordered signed rows")
        estimate = self.recover(backend, cap, rng, one_trial=one_trial)
        return self.translate(law.sample(rng), estimate)


class RowStateVector:
    """Finite reference backend for the exact prepared mask state and printed row XOR oracle."""

    def __init__(self, rows):
        self._signs = tuple(sum((lit < 0) << j for j, lit in enumerate(row)) for row in rows)
        self.calls = 0

    def prepare_schedules(self, bits, cap, schedule, rng, one_trial):
        self.calls = 0
        self.phases = [0]*(1 << bits)
        self.paths = {}
        for mask in range(1 << bits):
            path = schedule(mask)
            if len(path) <= cap:
                self.phases[mask] = 1
                self.paths[mask] = path
        if one_trial and rng.randrange(1 << bits) >= len(self.paths):
            self.paths.clear()
            self.measured = 0
            return False
        return True

    def indexed_row(self, slot, reference):
        self.calls += 1
        for mask, path in self.paths.items():
            row, character = path[slot] if slot < len(path) else (0, 0)
            if ((self._signs[row] ^ reference[row]) & character).bit_count() % 2:
                self.phases[mask] *= -1

    def erase_schedules_and_measure(self, rng):
        self.paths.clear()
        self.amplitudes = walsh(self.phases)
        self.measured = weighted_index([a*a for a in self.amplitudes], rng)
        return self.measured


def reference_sampler(geometry, decorated):
    law = PrivateLeafLaw(geometry.clauses, decorated)
    if not law.contracts(3):
        raise ArithmeticError("the registered cubic literal bond failed its contraction test")
    return law
