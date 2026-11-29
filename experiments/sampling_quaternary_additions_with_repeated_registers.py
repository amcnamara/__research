"""Exact named witnesses on signed addition networks with small repeated-register clusters."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, prod
from random import SystemRandom

from boolean_search_in_quaternary_additions import registered_packets
from componentwise_pinned_quaternary_trials import _ComponentTrials
from exact_selection_from_products_of_local_coins import ProductMenu
from quadratic_toss_product_contests import QuadraticProductMenu
from recovering_quaternary_addition_from_signed_packets import DIGITS, PacketTable
from reducing_all_closed_quaternary_additions import reduce_component
from root_support_on_mixed_quaternary_additions import _put, point
from sampling_closed_quaternary_additions import named_digit_word, port_sign


class BoundaryTrial:
    """A fixed boundary on one connected piece. A seed lifts to at most one word."""

    def __init__(self, piece, values):
        self.piece = piece
        self.shifts = dict.fromkeys(piece.tree.vertices, 0)
        for v, edge, frame in piece.fixed_ports:
            self.shifts[v] += frame[values[edge]]

    def from_seed(self, digits):
        return self.piece.tree.tree_trial(digits, shifts=self.shifts, free_root=self.piece.open)

    def trial(self, rng):
        return self.from_seed(rng.randrange(4) for _ in self.piece.tree.chords)

    def coin(self, rng):
        return self.trial(rng) is not None

    def possible(self):
        if self.piece.open:
            return True
        if not self.piece.tree.chords:
            return self.from_seed(()) is not None
        charges = {v: point(z) for v,z in self.shifts.items()}
        reduced, edges = reduce_component(charges, self.piece.matrices)
        return bool(edges or next(iter(reduced.values()))[0])

    def estimate(self, successes, rng):
        if not self.piece.tree.chords:
            return Fraction(1)  # Only feasible closed charts reach the estimator.
        hits = attempts = 0
        while hits < successes:
            hits += self.coin(rng)
            attempts += 1
        return Fraction(successes-1, attempts-1)


class _Piece:
    def __init__(self, vertices, adjacent, dangling, fixed, ends):
        loose = [edge for v in vertices for edge in dangling[v]]
        self.open = bool(loose)
        self.fixed_ports = tuple(incidence for v in vertices for incidence in fixed[v])
        self.boundary = tuple(sorted({edge for _,edge,_ in self.fixed_ports}))
        root = ends[loose[0]][0] if loose else vertices[0]
        order = [root]
        seen = {root}
        pivots = {}
        links = set(loose)
        for v in order:
            for w, edge in adjacent[v]:
                links.add(edge)
                if w not in seen:
                    seen.add(w)
                    pivots[w] = edge
                    order.append(w)
        if loose:
            # All free dangling ends meet an exterior vertex with no equation.
            order.insert(0, -1)
            pivots[root] = loose[0]
        self.tree = _ComponentTrials(order, pivots, dict.fromkeys(order, 0), ends, links)
        self.matrices = {}
        if not self.open:
            for edge in links:
                u, left, v, right = ends[edge]
                matrix = tuple(point(right[left.index(x)]) for x in DIGITS)
                _put(self.matrices, u, v, matrix)


class _Cluster:
    """Explicit feasible boundary words and their actual factors, with chart reuse."""

    def __init__(self, registers, pieces):
        self.registers = tuple(sorted(registers))
        self.pieces = tuple(pieces)
        self.words, self.rows = [], []
        caches = [dict() for _ in self.pieces]
        for word in product(DIGITS, repeat=len(self.registers)):
            values = dict(zip(self.registers, word))
            row = []
            for piece, cache in zip(self.pieces, caches):
                key = tuple(values[e] for e in piece.boundary)
                if key not in cache:
                    chart = BoundaryTrial(piece, values)
                    cache[key] = chart if chart.possible() else None
                chart = cache[key]
                if chart is None:
                    break
                row.append(chart)
            else:
                self.words.append(word)
                self.rows.append(tuple(row))
        self.menu = None
        if self.rows:
            active = [j for j, piece in enumerate(self.pieces) if piece.tree.chords
                      and any(row[j] is not self.rows[0][j] for row in self.rows[1:])]
            menu_type = QuadraticProductMenu if len(active) > 6 else ProductMenu
            self.menu = menu_type([[row[j].coin for j in active] for row in self.rows])

    def assignment(self, rng):
        index = self.menu.draw(rng) if self.menu.rows[0] else rng.randrange(len(self.words))
        return dict(zip(self.registers, self.words[index]))

    def estimate(self, successes, rng):
        estimates = {chart: chart.estimate(successes, rng) for chart in dict.fromkeys(
            chart for row in self.rows for chart in row
        )}
        return sum(prod(estimates[chart] for chart in row) for row in self.rows)


class RegisteredQuaternarySource:
    """Register pairs, signed packet tables and incidences recovered from received rows."""

    def __init__(self, rows, *, names=None):
        self.rows = tuple(map(tuple, rows))
        self.registers, groups = registered_packets(self.rows)
        self.tables = tuple(PacketTable(self.registers, ports, group) for ports, group in groups)
        used = {abs(x) for row in self.rows for x in row}
        self.names = max(used) if names is None else names
        if type(self.names) is not int or self.names < max(used):
            raise ValueError("declared width must include all received names")
        self.padding = tuple(i for i in range(1, self.names+1) if i not in used)
        self.uses = [[] for _ in self.registers]
        for v, table in enumerate(self.tables):
            for j, edge in enumerate(table.ports):
                frame = tuple(port_sign(j)*x % 4 for x in table.frames[j])
                self.uses[edge].append((v, frame))
        self.repeated = tuple(e for e, ports in enumerate(self.uses) if len(ports) > 2)


class RepeatedQuaternaryLaw(RegisteredQuaternarySource):
    """Exact named witnesses in time polynomial in N and 4**max_cluster."""

    def __init__(self, rows, *, names=None):
        super().__init__(rows, names=names)
        self.pieces = self._layout(set(self.repeated))
        self.clusters = self._clusters()
        self.nonempty = all(cluster.words for cluster in self.clusters)
        power = sum(len(piece.tree.chords) for piece in self.pieces)
        self.seed_count = 1 << (2*power + len(self.padding))

    def _layout(self, fixed_edges):
        adjacent, dangling, fixed = defaultdict(list), defaultdict(list), defaultdict(list)
        ends = {}
        for edge, ports in enumerate(self.uses):
            if edge in fixed_edges:
                for v, frame in ports:
                    fixed[v].append((v, edge, frame))
            elif len(ports) == 1:
                v, frame = ports[0]
                ends[edge] = v, frame, -1, DIGITS
                dangling[v].append(edge)
            else:
                (u,left),(v,right) = ports
                ends[edge] = u, left, v, right
                adjacent[u].append((v, edge))
                adjacent[v].append((u, edge))
        seen = set()
        pieces = []
        for root in range(len(self.tables)):
            if root in seen:
                continue
            seen.add(root)
            vertices = [root]
            for u in vertices:
                for v, _ in adjacent[u]:
                    if v not in seen:
                        seen.add(v)
                        vertices.append(v)
            pieces.append(_Piece(vertices, adjacent, dangling, fixed, ends))
        return tuple(pieces)

    def _clusters(self):
        incident = defaultdict(list)
        constant = []
        for piece in self.pieces:
            if not piece.open:
                if not piece.boundary:
                    constant.append(piece)
                for edge in piece.boundary:
                    incident[edge].append(piece)
        groups = [_Cluster((), constant)] if constant else []
        seen = set()
        for root in self.repeated:
            if root in seen:
                continue
            sites = [root]
            seen.add(root)
            local = {}
            for e in sites:
                for piece in incident[e]:
                    if piece in local:
                        continue
                    local[piece] = True
                    for other in piece.boundary:
                        if other not in seen:
                            sites.append(other)
                            seen.add(other)
            groups.append(_Cluster(sites, local))
        return tuple(groups)

    def _digit_extensions(self, values, free, layouts):
        if not free:
            yield values
            return
        depth = 0
        next_digit = [0]*len(free)
        while depth >= 0:
            edge = free[depth]
            if next_digit[depth] == 4:
                next_digit[depth] = 0
                values.pop(edge)
                depth -= 1
                continue
            values[edge] = next_digit[depth]
            next_digit[depth] += 1
            if layouts[depth] is None:
                layouts[depth] = self._layout(set(values))
            if all(BoundaryTrial(piece, values).possible() for piece in layouts[depth]):
                if depth+1 == len(free):
                    yield values
                else:
                    depth += 1

    def witnesses(self):
        """Enumerate all perfect named words with polynomial delay after cluster compilation."""
        if not self.nonempty:
            return
        repeated = set(self.repeated)
        free = [e for e in range(len(self.registers)) if e not in repeated]
        layouts = [None]*len(free)
        for words in product(*(cluster.words for cluster in self.clusters)):
            values = {e: x for c, word in zip(self.clusters, words) for e, x in zip(c.registers,word)}
            for digits in self._digit_extensions(values, free, layouts):
                for padding in range(1 << len(self.padding)):
                    yield named_digit_word(self.registers, self.tables, self.padding, digits, padding)

    def witness(self, *, excluded=()):
        """Return a perfect named word outside the explicitly supplied list, if one exists."""
        known = set(excluded)
        return next((word for word in self.witnesses() if word not in known), None)

    def draw(self, rng=None):
        if not self.nonempty:
            raise ValueError("the repeated-register source has no perfect word")
        rng = SystemRandom() if rng is None else rng
        values = {e: x for cluster in self.clusters for e, x in cluster.assignment(rng).items()}
        for piece in self.pieces:
            chart = BoundaryTrial(piece, values)
            assignment = chart.trial(rng)
            while assignment is None:
                assignment = chart.trial(rng)
            values.update(assignment)
        return named_digit_word(self.registers, self.tables, self.padding, values,
                                rng.getrandbits(len(self.padding)))

    def relative_named_count(self, epsilon, confidence_bits, *, rng=None):
        epsilon = Fraction(epsilon)
        if not 0 < epsilon < 1 or type(confidence_bits) is not int or confidence_bits < 1:
            raise ValueError("use a relative error in (0,1) and positive confidence bits")
        if not self.nonempty:
            return Fraction(0)
        cyclic = sum(not piece.open and bool(piece.tree.chords) for piece in self.pieces)
        if not cyclic:
            return Fraction(self.seed_count * prod(len(c.words) for c in self.clusters))
        rng = SystemRandom() if rng is None else rng
        successes = 2 + ceil(8*cyclic/epsilon**2)
        batches = [self.seed_count * prod(c.estimate(successes, rng) for c in self.clusters)
                   for _ in range(8*confidence_bits+1)]
        return sorted(batches)[len(batches)//2]

    def physical_sampler(self, retained, *, tolerance=None):
        from completing_balanced_physical_witnesses import balanced_full_sampler
        if not self.nonempty:
            raise ValueError("balanced witness completion requires a feasible source")
        return balanced_full_sampler(self.names, self.rows, retained, self.draw, tolerance=tolerance)
