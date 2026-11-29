"""Relative counts and exact microscopic draws with evidence on named private leaves."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import cache
from math import isqrt, prod
from random import SystemRandom

from counting_cubic_fano_port_words import PortDeletion
from native_heat_bath_with_unbounded_source_degree import bernoulli
from native_sampling_after_summing_private_leaves import CoreForest
from thermal_fano_exterior_sampling import ceil_log2
from winding_at_signed_five_row_junctions import BITS, COLD, complete_source_word, thermal_table


def cross_ratio(table):
    return table[0][0] * table[1][1] / (table[0][1] * table[1][0])


@cache
def influence_upper(cross):
    """Round the log-message Lipschitz constant up to a 32-bit dyadic."""
    cross = min(cross, 1 / cross)
    scale = 1 << 32
    root = isqrt(cross.numerator * scale**2 // cross.denominator)
    a, b = scale * (scale - root), scale + root
    return F((a + b - 1) // b, scale)


def signed_table(triple, left, right):
    return tuple(tuple(triple[(a ^ (left < 0)) + (b ^ (right < 0))]
                       for b in BITS) for a in BITS)


def marked_edge_distance(edges):
    """Shortest line-graph distance between DIFFERENT false-pin occurrences."""
    incident = defaultdict(list)
    front, owner, dist = deque(), {}, {}
    for i, (v, w, marked) in enumerate(edges):
        incident[v].append(i)
        incident[w].append(i)
        if marked:
            front.append(i)
            owner[i], dist[i] = i, 0
    if len(front) < 2:
        return None
    best = None
    while front:
        i = front.popleft()
        if best is not None and 2 * dist[i] >= best:
            break
        for v in edges[i][:2]:
            for j in incident[v]:
                if j not in owner:
                    owner[j], dist[j] = owner[i], dist[i] + 1
                    front.append(j)
                elif owner[j] != owner[i]:
                    length = dist[i] + dist[j] + 1
                    best = length if best is None else min(best, length)
    return best


class ObservedLeafLaw:
    """Each original triple has a declared or occurrence-identified private leaf."""

    def __init__(self, clauses, decorated=False, pins=None, t=COLD, leaves=None):
        self.clauses = tuple(tuple(row) for row in clauses)
        if not self.clauses or any(len(row) != 3 or 0 in row or len(set(map(abs, row))) != 3
                                   for row in self.clauses):
            raise ValueError("expected nonempty proper signed source triples")
        counts = Counter(abs(lit) for row in self.clauses for lit in row)
        self.pins = dict(pins or {})
        if not self.pins.keys() <= counts.keys() or any(b not in BITS for b in self.pins.values()):
            raise ValueError("expected Boolean evidence on named source sites")
        self.decorated, self.t = decorated, F(t)
        if not 0 < self.t < 1:
            raise ValueError("expected activity strictly between zero and one")
        self.h = thermal_table(decorated, self.t)
        self.g = tuple(a + b for a, b in zip(self.h, self.h[1:]))
        if leaves is None:
            leaves = [next((abs(lit) for lit in reversed(row) if counts[abs(lit)] == 1), 0)
                      for row in self.clauses]
        leaves = tuple(leaves)
        if len(leaves) != len(self.clauses):
            raise ValueError("expected one declared private site per row")
        self.edges, self.bonds = [], []
        for row, site in zip(self.clauses, leaves):
            if counts[site] != 1 or site not in map(abs, row):
                raise ValueError("every declared leaf must occur once, in its own row")
            leaf = next(lit for lit in row if abs(lit) == site)
            u, v = (lit for lit in row if lit != leaf)
            truth = (self.pins[site] ^ (leaf < 0)) if site in self.pins else None
            self.edges.append((u, v, leaf))
            self.bonds.append(self.g if truth is None else self.h[truth:truth+3])
        core = {abs(lit) for edge in self.edges for lit in edge[:2]}
        self.ports = tuple(sorted(core - self.pins.keys()))
        self.fields = {v: [F(1), F(1)] for v in self.ports}
        self.neighbors = {v: {} for v in self.ports}
        self.active = []
        grouped = defaultdict(list)
        for (left, right, leaf), bond in zip(self.edges, self.bonds):
            if abs(left) > abs(right):
                left, right = right, left
            v, w = abs(left), abs(right)
            table = signed_table(bond, left, right)
            if v in self.pins or w in self.pins:
                if v not in self.pins:
                    for a in BITS:
                        self.fields[v][a] *= table[a][self.pins[w]]
                if w not in self.pins:
                    for b in BITS:
                        self.fields[w][b] *= table[self.pins[v]][b]
            elif cross_ratio(table) == 1:
                self.absorb(v, w, table)
            else:
                marked = abs(leaf) in self.pins and self.pins[abs(leaf)] == (leaf < 0)
                grouped[v, w].append((table, marked))
        for (v, w), parts in grouped.items():
            table = tuple(tuple(prod(mat[a][b] for mat, _ in parts) for b in BITS) for a in BITS)
            if cross_ratio(table) == 1:
                self.absorb(v, w, table)
            else:
                self.neighbors[v][w] = table
                self.neighbors[w][v] = tuple(zip(*table))
                self.active.extend((v, w, marked) for _, marked in parts)

    def absorb(self, v, w, table):
        for b in BITS:
            self.fields[v][b] *= table[b][0]
            self.fields[w][b] *= table[0][b] / table[0][0]

    def weight(self, free):
        if free.keys() != set(self.ports) or any(b not in BITS for b in free.values()):
            raise ValueError("expected exactly the free Boolean core sites")
        raw = self.pins | free
        factors = Counter((bond, (raw[abs(u)] ^ (u < 0)) + (raw[abs(v)] ^ (v < 0)))
                          for (u, v, _), bond in zip(self.edges, self.bonds))
        return (1 << (len(self.edges)+1)) * prod(bond[j]**n for (bond, j), n in factors.items())

    def restore(self, free, rng):
        raw = self.pins | free
        for u, v, leaf in self.edges:
            if abs(leaf) not in self.pins:
                j = (raw[abs(u)] ^ (u < 0)) + (raw[abs(v)] ^ (v < 0))
                raw[abs(leaf)] = bernoulli(self.h[j+1] / self.g[j], rng) ^ (leaf < 0)
        return complete_source_word(self.clauses, self.decorated, self.t, raw, rng)

    def solver(self):
        try:
            return CoreForest(self)
        except ValueError:
            if all(len(links) <= 2 for links in self.neighbors.values()):
                return DegreeTwoCore(self)
            return EvidenceDeletion(self)

    def relative_partition(self, epsilon):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative error must lie in (0,1]")
        solver = self.solver()
        return solver.partition(epsilon) if isinstance(solver, EvidenceDeletion) else solver.partition()

    def sample(self, rng=None):
        return self.solver().sample(SystemRandom() if rng is None else rng)


class DegreeTwoCore:
    """Exact two-state transfer on disjoint paths and cycles at arbitrary positive bond odds."""

    def __init__(self, law):
        self.law = law
        self.components = []
        seen = set()
        for start in sorted(law.ports, key=lambda v: len(law.neighbors[v])):
            if start in seen:
                continue
            sites = [start]
            seen.add(start)
            while True:
                v = sites[-1]
                if len(law.neighbors[v]) > 2:
                    raise ValueError("the transfer requires distinct-neighbor degree at most two")
                w = next((u for u in law.neighbors[v] if u not in seen), None)
                if w is None:
                    break
                seen.add(w)
                sites.append(w)
            bndry = law.neighbors[v].get(start) if len(sites) > 2 else None
            tails, weights = [], []
            for bit in BITS:
                tail = {v: tuple(bndry[b][bit] if bndry else F(1) for b in BITS)}
                for first, second in reversed(list(zip(sites, sites[1:]))):
                    edge = law.neighbors[first][second]
                    tail[first] = tuple(sum(edge[a][b] * law.fields[second][b] * tail[second][b]
                                            for b in BITS) for a in BITS)
                tails.append(tail)
                weights.append(law.fields[start][bit] * tail[start][bit])
            self.components.append((sites, weights, tails))

    def partition(self):
        law = self.law
        zero_local = (prod(a[0] for a in law.fields.values()) *
                      prod(mat[0][0] for v, links in law.neighbors.items()
                           for w, mat in links.items() if v < w))
        zero = law.weight(dict.fromkeys(law.ports, 0))
        return zero * prod(sum(ws) for _, ws, _ in self.components) / zero_local

    def sample(self, rng):
        law, free = self.law, {}
        for sites, weights, tails in self.components:
            bit = bernoulli(weights[1]/sum(weights), rng)
            free[sites[0]] = bit
            tail = tails[bit]
            for v, w in zip(sites, sites[1:]):
                row = law.neighbors[v][w][free[v]]
                mass = [row[b]*law.fields[w][b]*tail[w][b] for b in BITS]
                free[w] = bernoulli(mass[1]/sum(mass), rng)
        return law.restore(free, rng)


class EvidenceDeletion(PortDeletion):
    """Truncate by the smaller of the nonbacktracking and separated-mark path bounds."""

    def __init__(self, law):
        self.law = law
        self.initial = {v: a[1] / a[0] for v, a in law.fields.items()}
        self.theta = {v: {w: influence_upper(cross_ratio(mat)) for w, mat in links.items()}
                      for v, links in law.neighbors.items()}
        self.radius = 0
        for v, odds in self.initial.items():
            width = ceil_log2(max(odds, 1/odds))
            for mat in law.neighbors[v].values():
                width += ceil_log2(max(mat[a][b]/mat[1-a][b] for a in BITS for b in BITS))
            self.radius = max(width, self.radius)
        self.weak = max(influence_upper(cross_ratio(signed_table(bond, 1, 1)))
                        for bond in (law.g, law.h[1:]))
        self.degree = max(Counter(v for edge in law.active for v in edge[:2]).values(), default=0)
        self.nmarks = sum(marked for _, _, marked in law.active)
        self.separation = marked_edge_distance(law.active)

    def depth(self, total_log_error):
        if total_log_error <= 0:
            raise ValueError("expected a positive log error budget")
        n = len(self.initial)
        if n * self.radius <= total_log_error:
            return 0
        suffix = {(v, w): F(1) for v, links in self.theta.items() for w in links}
        for depth in range(1, n):
            mass = {v: sum(theta * suffix[v, w] for w, theta in links.items())
                    for v, links in self.theta.items()}
            nonbacktracking = max(mass.values(), default=0)
            distance = self.separation
            allowed = min(depth, self.nmarks)
            if distance is not None:
                allowed = min(allowed, (depth + distance - 1) // distance)
            elif allowed:
                allowed = 1  # Each connected path can reach at most one marked occurrence.
            separated = (self.degree * max(0, self.degree-1)**(depth-1)
                         * self.weak**(depth-allowed))
            if n * self.radius * min(nonbacktracking, separated) <= total_log_error:
                return depth
            suffix = {(v, w): mass[w] - self.theta[w][v]*suffix[w, v] for v, w in suffix}
        return n
