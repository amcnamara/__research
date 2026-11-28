"""Exact cold draws of four-way triangle records using certified finite read radii."""

from fractions import Fraction as F
from itertools import combinations
from math import inf, prod
from random import SystemRandom

import networkx as nx

from counted_boundaries_on_a_private_clause_cycle import IDENTITY, matrix_product
from joint_parity_messages_for_clause_windows import BlockWindowLaw
from passive_packet_perfect_sample import weighted_index
from planar_cold_clause_partition import COLD


PATTERNS = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))


def separated_names(visits, gap=11):
    """Pack triangle names whose distinct sets of visits have cyclic distance at least gap."""
    if gap < 1:
        raise ValueError("use a positive cyclic separation")
    positions = {}
    for i, site in enumerate(visits):
        positions.setdefault(site, []).append(i)
    blocked = set()
    chosen = []
    for site in sorted(positions):
        if site not in blocked:
            chosen.append(site)
            for i in positions[site]:
                blocked.update(visits[(i+d) % len(visits)] for d in range(1-gap, gap))
    return tuple(chosen)


class TriangleRecordLaw:
    def __init__(self, law):
        self._load_geometry(law)
        self.tables = self.model.tables
        for first, second in self.tables:
            if any(b > a for a, b in zip(first, second)):
                raise ValueError("a difference increases the native private matrix")
            for matrix in (first, second):
                if not F(1, 2) <= F(matrix[0]*matrix[3], matrix[1]*matrix[2]) <= 2:
                    raise ValueError("a native bridge matrix exceeds the contraction odds")
        length = len(self.tables)
        distances = [[min(min(abs(a-b), length-abs(a-b)) for a in left for b in right)
                      for right in self.positions] for left in self.positions]
        self.scalar = self.model.scalar * prod(self.model.scales)
        self._build_maps(distances)

    def _load_geometry(self, law):
        self.model = BlockWindowLaw(law)
        self.positions = []
        self.core_weights = []
        self.frustrated = set()
        self.roles = {}
        for j, block in enumerate(self.model.blocks):
            marks = tuple(sorted(block.marks))
            if not block.cycle or len(block.edges) != 3 or len(marks) != 3:
                raise ValueError("the retained blocks must be fully marked geometric triangles")
            weights = tuple(prod(block.weights[block.marks[i]][b] for i, b in zip(marks, record))
                            for record in PATTERNS)
            if max(weights[1:]) > COLD*weights[0]:
                self.frustrated.add(j)
            self.positions.append(marks)
            self.core_weights.append(weights)
            self.roles.update((i, role) for role, i in enumerate(marks))
        self.size = len(self.positions)

    def _build_maps(self, distances):
        self.distances = distances
        if any(self.distances[i][j] < 11 for i, j in combinations(self.frustrated, 2)):
            raise ValueError("the unrestricted thermal triangles must have mutual tour distance at least eleven")
        self.last_radii = [max(d for d in row if d != inf) for row in self.distances]
        self.maps = []
        for i, distances in enumerate(self.distances):
            maps = []
            previous = F(0)
            end = self.last_radii[i]
            for radius in range(end+1):
                tail = min(F(1), F(480, 5**radius))
                if i not in self.frustrated:
                    tail = min(tail, 3*COLD)
                mass = 1-tail if radius < end else F(1)
                if mass > previous:
                    parents = tuple(j for j, d in enumerate(distances) if 0 < d <= radius)
                    maps.append((radius, mass-previous, parents))
                previous = mass
            self.maps.append(tuple(maps))

    def _matrix(self, i, record):
        return self.tables[i][PATTERNS[record][self.roles[i]]]

    def record_mass(self, records):
        matrix = IDENTITY
        for i, owner in enumerate(self.model.owners):
            matrix = matrix_product(matrix, self._matrix(i, records[owner]))
        return self.scalar * (matrix[0]+matrix[3]) * prod(w[records[j]] for j, w in enumerate(self.core_weights))

    def conditional(self, i, values):
        """Price the four alternatives at this triangle by the three ordered bridges."""
        marks = self.positions[i]
        length = len(self.model.owners)
        bridges = []
        for start, end in zip(marks, (*marks[1:], marks[0]+length)):
            product_matrix = IDENTITY
            for clock in range(start+1, end):
                j = clock % length
                product_matrix = matrix_product(product_matrix, self._matrix(j, values.get(self.model.owners[j], 0)))
            bridges.append(product_matrix)
        masses = []
        for record, weight in enumerate(self.core_weights[i]):
            matrix = IDENTITY
            for j, bridge in zip(marks, bridges):
                matrix = matrix_product(matrix_product(matrix, self._matrix(j, record)), bridge)
            masses.append(weight*(matrix[0]+matrix[3]))
        total = sum(masses)
        return tuple(F(mass, total) for mass in masses)

    def radius_weights(self, i, values, pins=None):
        """Generate the exact four-output law at each nested radius, reusing earlier floors."""
        pins = dict(pins or {})
        current = [F(0)]*4
        for r, mass, parents in self.maps[i]:
            if r == 0 and i not in self.frustrated and self.last_radii[i] > 0:
                limits = (1-3*COLD, 0, 0, 0)
            else:
                known = pins | {j: values[j] for j in parents}
                estimate = self.conditional(i, known)
                error = F(60, 5**r) if r < self.last_radii[i] else 0
                limits = [max(0, x-error) for x in estimate]
                if i not in self.frustrated:
                    limits[0] = max(limits[0], 1-3*COLD)
            remaining = mass
            increments = []
            for a, limit in enumerate(limits):
                extra = min(remaining, max(0, limit-current[a]))
                increments.append(extra)
                current[a] += extra
                remaining -= extra
            if remaining:
                raise ArithmeticError("reported conditional lower envelopes lost their guaranteed mass")
            yield r, tuple(x/mass for x in increments)

    def update_weights(self, i, radius, values, pins=None):
        for r, weights in self.radius_weights(i, values, pins):
            if r == radius:
                return weights
        raise ValueError("the requested radius has zero probability")

    def draw_records(self, rng=None, pins=None):
        rng = SystemRandom() if rng is None else rng
        pins = dict(pins or {})
        if any(i not in range(self.size) or bit not in range(4) for i, bit in pins.items()):
            raise ValueError("invalid pinned triangle record")
        history = {}
        pending = list(range(self.size))
        while pending:
            time = pending.pop()
            if time in history:
                continue
            i = time % self.size
            if i in pins:
                history[time] = None, ()
                continue
            maps = self.maps[i]
            radius, _, parents = maps[weighted_index([p for _, p, _ in maps], rng)]
            previous = tuple(time-1-(time-1-j) % self.size for j in parents if j not in pins)
            history[time] = radius, previous
            pending.extend(previous)
        records = {}
        for time in sorted(history):
            i = time % self.size
            radius, previous = history[time]
            if radius is None:
                records[time] = pins[i]
            else:
                values = pins | {t % self.size: records[t] for t in previous}
                records[time] = weighted_index(self.update_weights(i, radius, values, pins), rng)
        return tuple(records[i] for i in range(self.size))

    def draw(self, rng=None, *, pins=None):
        rng = SystemRandom() if rng is None else rng
        records = self.draw_records(rng, pins)
        return self.complete_records(records, rng)

    def complete_records(self, records, rng=None):
        """Draw the native word conditional on an explicitly supplied full record vector."""
        rng = SystemRandom() if rng is None else rng
        if len(records) != self.size:
            raise ValueError("supply one record for every triangle")
        try:
            records = tuple(records[j] for j in range(self.size))
        except KeyError as error:
            raise ValueError("missing triangle record") from error
        if any(not isinstance(value, int) or value not in range(4) for value in records):
            raise ValueError("invalid triangle record")
        differences = {}
        for j, block in enumerate(self.model.blocks):
            for i, b in zip(self.positions[j], PATTERNS[records[j]]):
                differences[block.marks[i]] = b
        word = dict(self.model.law.core.fixed)
        word.update((v, rng.randrange(2)) for v in self.model.free)
        for vertices in nx.connected_components(self.model.graph):
            root = min(vertices)
            word[root] = 0 if root == 0 else rng.randrange(2)
            for a, b in nx.bfs_edges(self.model.graph, root):
                word[b] = word[a] ^ differences[tuple(sorted((a, b)))]
        word.pop(0, None)
        return self._complete(word, rng)

    def _complete(self, word, rng):
        return self.model.law.complete(word, COLD, None, rng)

    def marginal_lower(self, site, pins, limit):
        """Enumerate complete histories under a total cost cap; return four lower probabilities."""
        if site in pins:
            return tuple(F(x == pins[site]) for x in range(4))
        if len(pins) == self.size-1:
            return self.conditional(site, pins)
        lower = [F(0)]*4
        histories = [({site}, limit, F(1), {})]
        while histories:
            pending, left, mass, history = histories.pop()
            if pending:
                time = max(pending)
                i = time % self.size
                rest = pending - {time}
                for radius, probability, parents in self.maps[i]:
                    if 1+radius > left:
                        break
                    previous = tuple(time-1-(time-1-j) % self.size for j in parents if j not in pins)
                    # Every ancestor has lower time. Pending ancestors shared by two paths occur once.
                    histories.append((rest.union(previous), left-1-radius, mass*probability,
                                      history | {time: (radius, previous)}))
                continue
            times = sorted(history)
            outcomes = [(0, {}, mass)]
            while outcomes:
                k, records, weight = outcomes.pop()
                if k == len(times):
                    lower[records[site]] += weight
                    continue
                time = times[k]
                i = time % self.size
                radius, previous = history[time]
                values = pins | {t % self.size: records[t] for t in previous}
                for value, p in enumerate(self.update_weights(i, radius, values, pins)):
                    if p:
                        outcomes.append((k+1, records | {time: value}, weight*p))
        return tuple(lower)

    def partition_interval(self, relative_error, pins=None):
        """Deterministic relative enclosure for the native mass with the designated records pinned."""
        eps = F(relative_error)
        pins = dict(pins or {})
        if not 0 < eps <= 1 or any(i not in range(self.size) or r not in range(4) for i, r in pins.items()):
            raise ValueError("use relative error in (0,1] and valid triangle record pins")
        low, high = F(1), F(1)
        for i in sorted(range(self.size), key=lambda j: j in self.frustrated):
            if i in pins:
                continue
            limit = 1
            while True:
                lower = self.marginal_lower(i, pins, limit)
                missing = 1-sum(lower)
                choice = max(range(4), key=lower.__getitem__)
                if lower[choice] and missing <= eps*lower[choice]/(2*self.size):
                    break
                limit *= 2
            low *= lower[choice]
            high *= lower[choice]+missing
            pins[i] = choice
        weight = self.record_mass(pins)
        return weight/high, weight/low
