"""Read exact boundary costs of private binary planes and lift a weighted cut."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass, replace
from itertools import combinations

import networkx as nx

from css_regular_recognition import linear_solve
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from local_graph_cuts_after_one_shared_pivot_comparison import graph_cut_at_unknown_optimum
from optimizing_whole_star_failures_on_linear_interfaces import StarInterface, tagged_insert
from readout_frontier import basis_insert
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_graphic_whole_star_comparisons_after_parity_pins import (
    lift_graph_values, standard_columns,
)
from signed_cut_decoding_when_original_rows_are_graphic import tree_signs
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def seven_point_planes(columns):
    points = set(columns)-{0}
    found = set()
    for a in sorted(points):
        # Use the least point and one representative from each of its two-point cosets.
        pairs = [b for b in points if a < b < (a ^ b) and (a ^ b) in points]
        for b, c in combinations(pairs, 2):
            if (b ^ c) in points and (a ^ b ^ c) in points:
                plane = tuple(sorted((a, b, c, a^b, a^c, b^c, a^b^c)))
                if plane[0] == a:
                    found.add(plane)
    return sorted(found)


def in_span(basis, vector):
    while vector:
        row = basis.get(vector.bit_length()-1)
        if row is None:
            return False
        vector ^= row
    return True


@dataclass(frozen=True)
class PlaneTable:
    basis: tuple
    boundary: int
    prices: tuple
    witnesses: tuple


class PlaneReduction:
    def __init__(self, blocks):
        self.original = tuple(tuple(block) for block in blocks)
        self.terms = Counter()
        self.floor = 0
        self.tables = []
        for block in self.original:
            if any(a for a, _ in block):
                self.terms[tuple(sorted(set(block)))] += 1
            else:
                self.floor += int(any(rhs for _, rhs in block))
        candidates = seven_point_planes(a for block in self.terms for a, _ in block)
        while True:
            for plane in candidates:
                if self.eliminate(plane):
                    candidates.remove(plane)
                    break
            else:
                return

    def eliminate(self, plane):
        inside = set(plane) | {0}
        packet = [block for block in self.terms if all(a in inside for a, _ in block)]
        if {a for block in packet for a, _ in block if a} != set(plane):
            return False
        remaining = self.terms.keys()-set(packet)
        outside = {}
        for block in remaining:
            for a, _ in block:
                basis_insert(outside, a)
        boundary = [a for a in plane if in_span(outside, a)]
        if len(boundary) > 1:
            return False
        port = next(iter(boundary), 0)
        standard, rank = standard_columns(plane)
        assert rank == 3
        basis = tuple(plane[standard.index(1 << j)] for j in range(rank))
        prices = [None] * (2 if port else 1)
        witnesses = [None] * len(prices)
        for x in range(8):
            values = {a: (x & col).bit_count() % 2 for a, col in zip(plane, standard)}
            values[0] = 0
            price = sum(self.terms[block] for block in packet
                        if any(values[a] != bit for a, bit in block))
            z = values[port]
            if prices[z] is None or price < prices[z]:
                prices[z], witnesses[z] = price, x
        for block in packet:
            del self.terms[block]
        self.floor += min(prices)
        if port and prices[0] != prices[1]:
            preferred = int(prices[1] < prices[0])
            self.terms[((port, preferred),)] += abs(prices[1]-prices[0])
        self.tables.append(PlaneTable(basis, port, tuple(prices), tuple(witnesses)))
        return True

    def extend(self, equations):
        reached = {}
        def prescribe(row, rhs):
            if tagged_insert(reached, row, rhs):
                raise ArithmeticError("incompatible plane or residual evaluation")
        for row, rhs in equations:
            prescribe(row, rhs)
        for table in reversed(self.tables):
            z = 0
            row = table.boundary
            while row:
                piece = reached.get(row.bit_length()-1)
                if piece is None:
                    raise ArithmeticError("the remaining coefficients lost the boundary")
                row ^= piece[0]
                z ^= piece[1]
            x = table.witnesses[z]
            for j, a in enumerate(table.basis):
                prescribe(a, (x >> j) & 1)
        x = linear_solve(reached.values())
        if x is None:
            raise ArithmeticError("backtrace lost the common exterior")
        return x

    def graph_word(self, *, recognizer=None):
        received = [(a, bit, weight) for block, weight in self.terms.items() for a, bit in block]
        columns = [a for a, _, _ in received]
        standard, rank = standard_columns(columns)
        edges = graphic_edges(standard, rank, recognizer)
        if edges is None:
            return None
        endpoint = dict(zip(columns, edges))
        self.series = MeasuredSeries(received)
        reduced_edges = [(*endpoint[a], int(coupling < 0), abs(coupling))
                         for a, coupling in self.series.remaining.items()]
        graph = WeightedCut(reduced_edges)
        cut = graph.solve(len(self.original), self.floor+self.series.floor)
        exterior = {a: cut[u]^cut[v] for a, (u,v) in endpoint.items()
                    if a in self.series.remaining}
        equations = self.series.extend(exterior).items()
        x = self.extend(equations)
        dirty = sum(any((a & x).bit_count() % 2 != rhs for a, rhs in block)
                    for block in self.original)
        precise = self.floor + sum(w for block,w in self.terms.items()
                                   if any((a & x).bit_count() % 2 != b for a,b in block))
        if dirty != precise:
            raise ArithmeticError("the boundary prices do not equal the lifted whole-star loss")
        return x, dirty


def series_classes(points):
    standard, _ = standard_columns(points)
    units = {col: i for i,col in enumerate(standard) if col.bit_count() == 1}
    syndrome = [0] * len(points)
    flag = 1
    for i, col in enumerate(standard):
        if col.bit_count() >= 2:
            syndrome[i] = flag
            while col:
                bit = col & -col
                syndrome[units[bit]] |= flag
                col ^= bit
            flag <<= 1
    classes = defaultdict(list)
    for a, column in zip(points, syndrome):
        if column:
            classes[column].append(a)
    return classes.values()


@dataclass(frozen=True)
class SeriesTable:
    members: tuple
    boundary: int
    preferred: int
    weight: int


class MeasuredSeries:
    """Send a series class's exact parity price to its measured sum column."""
    def __init__(self, requests):
        self.floor = 0
        self.remaining = {}
        for a, rhs, weight in requests:
            if a:
                self.add(a, -weight if rhs else weight)
            else:
                self.floor += rhs*weight
        self.tables = []
        for group in series_classes(tuple(self.remaining)):
            if len(group) < 2:
                continue
            boundary = 0
            for a in group:
                boundary ^= a
            if boundary == 0 or boundary not in self.remaining:
                continue
            # The circuit consisting of this class and its sum makes the sum
            # a singleton series class. It remains available for every message.
            assert boundary not in group
            members = tuple((a, self.remaining.pop(a)) for a in group)
            preferred = sum(c < 0 for _, c in members) % 2
            weight = min(abs(c) for _, c in members)
            self.tables.append(SeriesTable(members, boundary, preferred, weight))
            self.add(boundary, -weight if preferred else weight)

    def add(self, a, coupling):
        old = self.remaining.get(a, 0)
        self.remaining[a] = old+coupling
        self.floor += (abs(old)+abs(coupling)-abs(old+coupling))//2

    def extend(self, outside):
        values = {0: 0, **outside}
        for table in self.tables:
            for a, c in table.members:
                values[a] = int(c < 0)
            if values[table.boundary] != table.preferred:
                cheapest, _ = min(table.members, key=lambda item: abs(item[1]))
                values[cheapest] ^= 1
        return values


class WeightedCut:
    """Minimize over parallel edges and degree-at-most-two vertices, with backtrace."""
    def __init__(self, edges):
        self.graph = nx.Graph()
        self.floor = 0
        self.history = []
        for u, v, target, weight in edges:
            self.graph.add_nodes_from((u, v))
            if u == v:
                self.floor += target*weight
            else:
                self.add(u, v, -weight if target else weight)
        todo = deque(v for v in self.graph if self.graph.degree(v) <= 2)
        while todo:
            v = todo.popleft()
            if v not in self.graph or self.graph.degree(v) > 2:
                continue
            neighbors = tuple((u, e["coupling"]) for u, e in self.graph[v].items())
            self.graph.remove_node(v)
            self.history.append((v, neighbors))
            if len(neighbors) == 2:
                (u, a), (w, b) = neighbors
                price = min(abs(a), abs(b))
                self.add(u, w, -price if (a < 0) != (b < 0) else price)
            todo.extend(u for u, _ in neighbors if self.graph.degree(u) <= 2)

    def add(self, u, v, coupling):
        old = self.graph.get_edge_data(u, v, {}).get("coupling", 0)
        total = old + coupling
        self.floor += (abs(old)+abs(coupling)-abs(total))//2
        if total:
            self.graph.add_edge(u, v, coupling=total, weight=abs(total))
        elif old:
            self.graph.remove_edge(u, v)

    def extend(self, bits):
        bits = dict(bits)
        for v, neighbors in reversed(self.history):
            def local(bit):
                return sum(abs(a) for u, a in neighbors if (bit ^ bits[u]) != (a < 0))
            bits[v] = int(local(1) < local(0))
        return bits

    def solve(self, stars, packet_floor):
        forest = nx.maximum_spanning_tree(self.graph)
        edges = [(u,v) for u,v in forest.edges()]
        cut = tree_signs(edges, [forest[u][v]["coupling"] < 0 for u,v in edges])
        cost = self.floor + packet_floor
        weighted = [(u,v,e["coupling"]) for u,v,e in self.graph.edges(data=True)]
        cost += sum(abs(a) for u,v,a in weighted if (cut[u]^cut[v]) != (a < 0))
        if weighted and 16*cost >= stars:
            edges = [(u,v) for u,v,a in weighted for _ in range(abs(a))]
            right = [int(a < 0) for _,_,a in weighted for _ in range(abs(a))]
            cut, _ = graph_cut_at_unknown_optimum(edges, right)
        return self.extend(cut)


class PacketStars:
    def __init__(self, rows, *, recognizer=None, designation=None):
        self.stars = StarInterface(rows, designation)
        self.recognizer = recognizer
        self.owners = [i for i, block in enumerate(self.stars.reduced) for _ in block]
        equations = [eq for block in self.stars.reduced for eq in block]
        self.columns = [a for a, _ in equations]
        self.labels = [b for _, b in equations]
        self.standard, _ = standard_columns(self.columns)
        source = iter(zip(self.standard, self.labels))
        blocks = [tuple(next(source) for _ in block) for block in self.stars.reduced]
        self.reduction = PlaneReduction(blocks)

    def solve(self):
        found = self.reduction.graph_word(recognizer=self.recognizer)
        if found is None:
            return None
        x, bad = found
        values = [(a & x).bit_count() % 2 for a in self.standard]
        result = lift_graph_values(self.stars, self.owners, self.columns, self.labels, (), 0, values)
        if result.bad != bad:
            raise ArithmeticError("marked bridge restoration changed the number of bad stars")
        return result


def native_packet_word(printed, **options):
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    result = PacketStars(rows, **options).solve()
    if result is None:
        return None
    word = _physical_word(printed, rows, decorated, mapping, result.word, result.cost)
    return replace(result, word=word)
