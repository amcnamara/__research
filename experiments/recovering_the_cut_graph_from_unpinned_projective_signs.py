"""Read the hidden weak points and cut graph directly from a signed projective print."""

from collections import deque
from fractions import Fraction as Q
from itertools import combinations

import networkx as nx

from conditional_implication_moments import solve_gf2
from decoding_mutually_dependent_projective_port_blocks import ProjectivePortSource
from estimating_full_projective_means_from_the_weak_pair_table import WeakPairTable
from four_class_fano_cells import plane_spins
from projective_line_native_profiles import recognize_quartets
from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_signed_projective_line_quartets import complete_minimum_source_word
from transporting_full_projective_laws_through_weak_sites import WeakProjectiveSites


def line_votes(geometry, signs):
    """Count the failed four-line identities, one bit per external test vertex."""
    n = geometry.order
    if type(signs) is not int or not 0 <= signs < 1 << len(geometry.lines):
        raise ValueError("a binary sign is required on every projective line")
    raw = signs.to_bytes((len(geometry.lines) + 7) // 8, "little")
    rows = [0] * n
    bits = [1 << i for i in range(n)]
    for j, (a, b, c) in enumerate(geometry.lines):
        if raw[j // 8] >> (j % 8) & 1:
            rows[a] |= bits[b] | bits[c]
            rows[b] |= bits[a] | bits[c]
            rows[c] |= bits[a] | bits[b]
    full = (1 << n) - 1
    steps = [(1 << j, full // (1 + (1 << (1 << j)))) for j in range(n.bit_length() - 1)]
    translations = [[(width, low) for width, low in steps if a & width] for a in range(n)]
    loads = [0] * n
    corrected = bytearray(raw)
    for j, (a, b, c) in enumerate(geometry.lines):
        shifted = rows[b]
        for width, low in translations[a]:
            shifted = ((shifted & low) << width) | ((shifted >> width) & low)
        count = (rows[a] ^ shifted ^ rows[c]).bit_count()
        mask = 1 << (j % 8)
        failures = n - count if raw[j // 8] & mask else count
        loads[a] += failures
        loads[b] += failures
        loads[c] += failures
        if 2 * failures > n - 4:
            corrected[j // 8] ^= mask
    return loads, int.from_bytes(corrected, "little")


def voted_weak_model(geometry, signs, ratio=Q(1, 2)):
    n = geometry.order
    loads, corrected = line_votes(geometry, signs)
    tests = (n // 2 - 1) * (n - 4)
    weak = {a for a in range(1, n) if 3 * loads[a] > tests}
    data = corrected.to_bytes((len(geometry.lines) + 7) // 8, "little")
    col = [0] + [1 << (a - 1) for a in range(1, n)]
    equations = ((col[a] | col[b] | col[c], (data[i // 8] >> (i % 8)) & 1)
                 for i, (a, b, c) in enumerate(geometry.lines)
                 if a not in weak and b not in weak and c not in weak)
    center = solve_gf2(equations)
    if center is None:
        raise ValueError("corrected all-strong line equations are inconsistent")
    try:
        return WeakProjectiveSites(geometry, signs, center, ratio, weak)
    except ValueError:
        if not weak or len(weak) > 2 * (n.bit_length() - 1) or 12 * len(weak) >= n:
            raise
    # Different fillings leave the corrected strong section fixed and can lower the outside degree.
    sites = sorted(weak)
    strong = [geometry.stars[a] for a in range(1, n) if a not in weak]
    errors = geometry.syndrome(center) ^ signs
    word = center
    for step in range(1, 1 << len(sites)):
        a = sites[(step & -step).bit_length() - 1]
        word ^= 1 << (a - 1)
        errors ^= geometry.stars[a]
        degree = max((errors & star).bit_count() for star in strong)
        if 12 * (degree + len(weak)) < n:
            return WeakProjectiveSites(geometry, signs, word, ratio, weak)
    raise ValueError("all fillings of the measured weak set fail the outside defect bound")


def candidate_clusters(geometry, weak):
    points = set(weak)
    if not points:
        return
    base = min(points)
    # A period takes base to another weak point, so only |A| translations need testing.
    periods = {base ^ b for b in points if all(a ^ base ^ b in points for a in points)}
    remaining = points.copy()
    classes = []
    while remaining:
        a = min(remaining)
        group = tuple(sorted(a ^ d for d in periods))
        classes.append(group)
        remaining.difference_update(group)
    if len(classes) > 1:
        yield tuple(classes)
        return
    # Two Sidon labels can themselves be interchanged by a translation.
    # Every index-two subspace of their affine difference space is an ambient linear cut.
    seen = set()
    for label in range(1, geometry.order):
        first = tuple(sorted(a for a in points if ((a ^ base) & label).bit_count() % 2 == 0))
        if len(first) * 2 == len(points) and first not in seen:
            seen.add(first)
            yield first, tuple(sorted(points.difference(first)))


def edge_orientation(order, edges):
    """Return one vertex sign per component satisfying all supplied edge products."""
    adj = [[] for _ in range(order)]
    for a, b, product in edges:
        adj[a].append((b, product))
        adj[b].append((a, product))
    values = [0] * order
    for root in range(order):
        if values[root]:
            continue
        values[root] = 1
        queue = deque([root])
        while queue:
            a = queue.popleft()
            for b, product in adj[a]:
                wanted = values[a] * product
                if values[b] == -wanted:
                    return None
                if not values[b]:
                    values[b] = wanted
                    queue.append(b)
    return values


def identify_pairs(model, groups):
    table = WeakPairTable(model)
    if any(table.fields):
        return None
    index = {a: i for i, a in enumerate(model.weak)}
    signed = table.pairs
    local = {}
    for group in groups:
        root = index[group[0]]
        for a in group:
            local[a] = 1 if index[a] == root else signed[root][index[a]]
        if any(signed[index[a]][index[b]] != local[a] * local[b] for a, b in combinations(group, 2)):
            return None
    modes = [[] for _ in groups]
    edges = []
    for i, j in combinations(range(len(groups)), 2):
        block = [[local[a] * local[b] * signed[index[a]][index[b]] for b in groups[j]]
                 for a in groups[i]]
        corner = block[0][0]
        if all(bit == corner for row in block for bit in row):
            edges.append((i, j, -corner))
            continue
        left = [row[0] for row in block]
        right = [bit * corner for bit in block[0]]
        if sum(left) or sum(right) or any(bit != a * b for row, a in zip(block, left)
                                         for bit, b in zip(row, right)):
            return None
        for group_id, vector in ((i, left), (j, right)):
            if any(sum(x * y for x, y in zip(vector, previous)) for previous in modes[group_id]):
                return None
            modes[group_id].append(vector)
    orientations = edge_orientation(len(groups), edges)
    if orientations is None:
        return None
    center = model.center
    for group, sign in zip(groups, orientations):
        for a in group:
            if local[a] * sign < 0:
                center ^= 1 << (a - 1)
    return center, tuple((i, j) for i, j, _ in edges)


class RecoveredCutGraph:
    def __init__(self, geometry, signs, ratio=Q(1, 2)):
        self.model = voted_weak_model(geometry, signs, ratio)
        for groups in candidate_clusters(geometry, self.model.weak):
            result = identify_pairs(self.model, groups)
            if result is not None:
                self.groups = groups
                self.base, self.edges = result
                break
        else:
            raise ValueError("the measured weak table has no certified cut representation")
        self.baseline = self.model.loss(self.base)
        self.length = len(self.groups[0])
        self.group_masks = [sum(1 << (a - 1) for a in group) for group in groups]
        self.adj = [[] for _ in groups]
        for i, j in self.edges:
            self.adj[i].append(j)
            self.adj[j].append(i)

    def point_word(self, cut):
        if len(cut) != len(self.groups) or any(b not in (0, 1) for b in cut):
            raise ValueError("expected one cut bit per recovered cluster")
        word = self.base
        for bit, mask in zip(cut, self.group_masks):
            if bit:
                word ^= mask
        return word

    def cut_size(self, cut):
        return sum(cut[i] != cut[j] for i, j in self.edges)

    def round_means(self, scaled_means):
        values = list(scaled_means)
        for i, neighbors in enumerate(self.adj):
            values[i] = -self.length if sum(values[j] for j in neighbors) > 0 else self.length
        return tuple(int(x < 0) for x in values)

    def round_points(self, point_word):
        m = self.model
        m.g.syndrome(point_word)
        support = min((point_word ^ m.center ^ phase for phase in m.g.linear),
                      key=lambda w: (w.bit_count(), w))
        relative = (m.center ^ (support & m.weak_mask)) ^ self.base
        means = [self.length - 2 * (relative & mask).bit_count() for mask in self.group_masks]
        return self.round_means(means)

    def solve(self):
        """Solve bipartite, planar and logarithmic cycle-rank graphs and otherwise find a half-edge cut."""
        q = len(self.groups)
        all_crossed = edge_orientation(q, [(i, j, -1) for i, j in self.edges])
        if all_crossed is not None:
            return tuple(int(x < 0) for x in all_crossed), True
        if nx.check_planarity(nx.Graph(self.edges))[0]:
            spins = plane_spins({edge: Q(1) for edge in self.edges})
            return tuple(int(spins.get(i, 1) < 0) for i in range(q)), True
        # Tree paths as edge masks give each chord's binary fundamental cycle.
        paths = [None] * q
        numbered = [[] for _ in self.groups]
        for e, (i, j) in enumerate(self.edges):
            numbered[i].append((j, e))
            numbered[j].append((i, e))
        tree = set()
        for root in range(q):
            if paths[root] is not None:
                continue
            paths[root] = 0
            queue = deque([root])
            while queue:
                i = queue.popleft()
                for j, e in numbered[i]:
                    if paths[j] is None:
                        paths[j] = paths[i] ^ (1 << e)
                        tree.add(e)
                        queue.append(j)
        cycles = [paths[i] ^ paths[j] ^ (1 << e) for e, (i, j) in enumerate(self.edges) if e not in tree]
        if len(cycles) > 2 * q.bit_length():
            return self.round_means([0] * q), False
        target = sum((cycle.bit_count() % 2) << h for h, cycle in enumerate(cycles))
        best = {0: 0}
        for e in range(len(self.edges)):
            column = sum(((cycle >> e) & 1) << h for h, cycle in enumerate(cycles))
            previous = list(best.items())
            for syndrome, mask in previous:
                moved = syndrome ^ column
                if moved not in best or mask.bit_count() + 1 < best[moved].bit_count():
                    best[moved] = mask | (1 << e)
        misses = best[target]
        solved = edge_orientation(q, [(i, j, 1 if (misses >> e) & 1 else -1)
                                      for e, (i, j) in enumerate(self.edges)])
        assert solved is not None
        return tuple(int(x < 0) for x in solved), True


class NativeRecoveredCut:
    def __init__(self, geometry, signs, names, coordinates, complete):
        self.graph = RecoveredCutGraph(geometry, signs)
        self.port_literals = [v if coordinates is None else coordinates[v] for v in names[1:]]
        self.complete = complete

    @classmethod
    def joined(cls, source):
        return cls(source.geometry, source.signs, source.names, source.output_coordinates, source.complete_at_ports)

    @classmethod
    def single(cls, rows, decorated=False, coordinates=None):
        rows = tuple(tuple(row) for row in rows)
        geometry, names, signs = recognize_quartets(rows)
        def complete(port):
            values = {v: (port >> (i - 1)) & 1 for i, v in enumerate(names) if i}
            full = complete_minimum_source_word(rows, decorated, values)
            if coordinates is None:
                return full
            return {abs(v): full[a] ^ (v < 0) for a, v in coordinates.items()}
        return cls(geometry, signs, names, coordinates, complete)

    @classmethod
    def from_printed(cls, printed, *, joined=True):
        if joined:
            return cls.joined(ProjectivePortSource.from_printed(printed))
        rows, decorated, coordinates = recover_printed_junctions(printed)
        return cls.single(rows, decorated, coordinates)

    def lift(self, cut):
        return self.complete(self.graph.point_word(cut))

    def read_ports(self, full):
        return sum((full[abs(v)] ^ (v < 0)) << i for i, v in enumerate(self.port_literals))

    def read_cut(self, full):
        return self.graph.round_points(self.read_ports(full))
