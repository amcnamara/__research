"""One graph question, two physical kernel words, no individual pad input.

At each prime withhold a set of positions contained in old-zero pads.
The set must suffice for the shortening to kill both evaluation messages.
The same physical permutation is used for the two lists of columns.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product

from common_old_zeros_from_unlabelled_scattered_coordinates import match_supports
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import dot
from reading_a_coloring_from_scaled_demand_quotients import chart_from_rays
from restoring_graph_blocks_from_numbered_pad_measurements import private_rows, signals


def components(local, m):
    """Use the systematic basis of the measured private subspace."""
    support = [{j for j, x in enumerate(row) if x} for row in local]
    parent = defaultdict(list)
    for i, row in enumerate(support):
        for j in row:
            parent[j].append(i)
    live = set(range(len(local)))
    while live:
        todo = [live.pop()]
        columns = set()
        rows = []
        while todo:
            i = todo.pop()
            rows.append(i)
            for j in support[i]-columns:
                for k in parent[j]:
                    if k in live:
                        todo.append(k)
                        live.remove(k)
            columns.update(support[i])
        if len(columns) > m:
            raise ValueError("private component larger than a block")
        ids = tuple(sorted(columns))
        yield ids, tuple(tuple(local[i][j] for i in rows) for j in ids)


def measure(q, checks, m, pad):
    H = tuple(map(tuple, checks))
    n = len(H[0])
    if not set(pad) <= set(range(n)):
        raise ValueError("invalid pad subset")
    coords = tuple(j for j in range(n) if j not in pad)
    W = basis(q, (tuple(h[j] for j in coords) for h in H), len(coords))
    local = private_rows(q, W, m)
    parts = tuple(components(local, m))
    groups = defaultdict(set)
    tests = {}
    for t in signals(q, local, W, ()):
        if any(t.name):
            groups[t.name].update(coords[i] for i, x in enumerate(t.raw) if x)
            tests.setdefault(t.name, t.raw)
    scalar, = [name for name, group in groups.items() if len(group) > m]
    del groups[scalar]
    keys = {frozenset(group): name for name, group in groups.items()}
    if len(keys) != len(groups):
        raise ValueError("repeated support")
    return Arm(q, H, coords, W, parts, keys, scalar, tests)


@dataclass(frozen=True)
class Arm:
    q: int
    H: tuple
    coords: tuple
    W: tuple
    parts: tuple
    keys: dict
    scalar: tuple
    tests: dict

    def read(self, sequence, required):
        rays = {self.keys[s]: i for i, s in enumerate(sequence)}
        rank = len(self.W)-len(basis(self.q, rays, len(self.W)))
        chart, scales = chart_from_rays(self.q, rank+1, rays,
                                        dict.fromkeys(rays, 0), 0, required)
        names = tuple(self.keys[s] for s in sequence)
        return Realization(self, chart, scales, names)


@dataclass(frozen=True)
class Realization:
    arm: Arm
    chart: object
    scales: dict
    names: tuple

    def read_values(self, word):
        a = self.arm
        if any(dot(h, word) % a.q for h in a.H):
            raise ValueError("failed check")
        w = tuple(word[j] for j in a.coords)
        if sum(map(bool, word)) != sum(map(bool, w)):
            raise ValueError("outside shortening")
        if not dot(a.tests[a.scalar], w) % a.q:
            raise ValueError("zero padding scalar")
        diff = [self.scales[i]*dot(a.tests[v], w) % a.q
                for i, v in enumerate(self.names)]
        values = [0]*len(self.chart.values)
        for e, (i, j) in self.chart.edges.items():
            if i == 0:
                values[j] = diff[e]
        if any((values[j]-values[i]) % a.q != diff[e]
               for e, (i, j) in self.chart.edges.items()):
            raise ValueError("inconsistent star")
        return tuple(values)

    def lift(self, colors):
        q = self.arm.q
        constraints = [self.arm.scalar+(-1,)]
        for e, (i, j) in self.chart.edges.items():
            target = (colors[j]-colors[i])*pow(self.scales[e], -1, q) % q
            constraints.append(self.names[e]+(-target,))
        sol = next((v for v in basis(q, constraints, len(self.arm.W)+1) if v[-1]), None)
        if sol is None:
            raise ValueError("unsatisfied graph readings")
        inv = pow(sol[-1], -1, q)
        x = [dot(sol[:-1], col)*inv % q for col in zip(*self.arm.W)]
        # We need full support on each component inside an active block.
        # We need not know which those are. Leave infeasible parts unchanged.
        for ids, cols in self.arm.parts:
            for v in product(range(q), repeat=len(cols[0])):
                y = [(x[j]+dot(c, v)) % q for j, c in zip(ids, cols)]
                if all(y):
                    for j, a in zip(ids, y):
                        x[j] = a
                    break
        raw = [0]*len(self.arm.H[0])
        for j, a in zip(self.arm.coords, x, strict=True):
            raw[j] = a
        if any(dot(h, raw) % q for h in self.arm.H):
            raise ValueError("bad kernel lift")
        return tuple(raw)


class ColoringRequest:
    def __init__(self, H3, H5, m, pad3, pad5, *, clique=12):
        arms = [measure(q, H, m, frozenset(pad))
                for q, H, pad in [(3, H3, pad3), (5, H5, pad5)]]
        align = match_supports(arms[0].keys, arms[1].keys)
        left = tuple(sorted(align, key=min))
        right = tuple(align[c] for c in left)
        self.three, self.five = (arm.read(order, clique)
                                 for arm, order in zip(arms, (left, right)))
        a, b = self.three.chart, self.five.chart
        if (a.edges, a.universal) != (b.edges, b.universal):
            raise ValueError("inconsistent incidence")
        self.clique = clique
        self.removed = a.universal[:clique]
        self.vertices = tuple(i for i in range(len(a.values)) if i not in self.removed)
        self.edges = tuple((i, j) for i, j in a.edges.values()
                           if i not in self.removed and j not in self.removed)

    def answer(self, coloring):
        if (set(coloring) != set(self.vertices) or
                not all(x in range(15-self.clique) for x in coloring.values()) or
                any(coloring[i] == coloring[j] for i, j in self.edges)):
            raise ValueError("invalid coloring")
        colors = {v: i for i, v in enumerate(self.removed)}
        colors.update((i, x+self.clique) for i, x in coloring.items())
        x = self.three.lift(colors)
        y = self.five.lift(colors)
        if not all(a or b for a, b in zip(x, y, strict=True)):
            raise ValueError("uncovered position")
        return x, y

    def decode(self, x, y):
        """A physical cover on the two shortenings gives a graph witness."""
        if not all(a or b for a, b in zip(x, y, strict=True)):
            raise ValueError("uncovered position")
        left, right = self.three.read_values(x), self.five.read_values(y)
        colors = tuple(zip(left, right, strict=True))
        if any(colors[i] == colors[j] for i, j in self.three.chart.edges.values()):
            raise ValueError("not a graph cover")
        palette = sorted({colors[v] for v in self.vertices})
        if len(palette) > 15-self.clique:
            raise ValueError("too many colors")
        return {v: palette.index(colors[v]) for v in self.vertices}
