"""Uniform named witnesses on closed degree-two cyclic-addition packet networks."""

from fractions import Fraction as F
from itertools import product
from random import SystemRandom

from boolean_search_in_quaternary_additions import SWAP, registered_packets
from recovering_quaternary_addition_from_signed_packets import DIGITS, PacketTable
from second_word_on_degree_two_quaternary_networks import DegreeTwo
from single_order_quaternary_witnesses import DirectPacket


def port_sign(j):
    return -1 if j == 2 else 1


def edge_frames(left, right):
    """Use a common edge coordinate, with signed translations and at most one bit swap."""
    for crossed in (False, True):
        for s, b in product((1,-1), DIGITS):
            edge = tuple(s*(y-b) % 4 for y in left)
            second = tuple(SWAP[y] if crossed else y for y in edge)
            for t in (1,-1):
                c = (right[0]-t*second[0]) % 4
                if all((t*z+c) % 4 == y for z,y in zip(second, right)):
                    return crossed, (s,b), (t,c)
    raise AssertionError("the two double cosets cover the four-digit permutations")


def named_digit_word(registers, tables, padding_names, values, padding=0):
    bits = sum(((values[i] >> j)&1) << (name-1)
               for i,pair in enumerate(registers) for j,name in enumerate(pair))
    for table in tables:
        bits |= table.lift(values)
    return bits | sum(((padding >> j)&1) << (name-1) for j,name in enumerate(padding_names))


class AdditiveForestCounts:
    """Exact digit counts and unranking from independent residue vectors on tree roots."""

    def _finish(self, fixed, order, pivots):
        values = dict(fixed)
        for v in reversed(order):
            if v not in pivots:
                continue
            table, edge = self.tables[v], pivots[v]
            j = table.ports.index(edge)
            other = sum(port_sign(i)*table.frames[i][values[e]]
                        for i,e in enumerate(table.ports) if i != j)
            values[edge] = table.frames[j].index(-port_sign(j)*other % 4)
        return values

    def _prepare_counts(self):
        if self.suffix_counts is not None:
            return
        suffix = [{(0,)*len(self.roots): 1}]
        for values in reversed(self.contributions):
            current = {}
            for remainder, count in suffix[-1].items():
                for delta in values:
                    key = tuple((a+b) % 4 for a,b in zip(remainder, delta))
                    current[key] = current.get(key, 0)+count
            suffix.append(current)
        self.suffix_counts = suffix[::-1]

    def forest_count(self):
        self._prepare_counts()
        return self.suffix_counts[0].get(self.target, 0)

    def forest_unrank(self, index):
        if not 0 <= index < self.forest_count():
            raise IndexError("index outside the solution fiber")
        remaining = self.target
        digits = {}
        for i, (edge, values) in enumerate(zip(self.free, self.contributions)):
            for d, delta in enumerate(values):
                key = tuple((a-b) % 4 for a,b in zip(remaining, delta))
                count = self.suffix_counts[i+1].get(key, 0)
                if index < count:
                    digits[edge], remaining = d, key
                    break
                index -= count
        return self._finish(digits, self.order, self.pivot)


class ClosedQuaternaryLaw(AdditiveForestCounts):
    """The packet partition is recovered from the received signed source rows."""

    def __init__(self, rows, *, names=None):
        self.rows = tuple(map(tuple, rows))
        self.registers, groups = registered_packets(self.rows)
        self.tables = tuple(PacketTable(self.registers, ports, group) for ports,group in groups)
        self.graph = DegreeTwo(DirectPacket(p.ports) for p in self.tables)
        if self.graph.dangling or set(self.graph.edges) != set(range(len(self.registers))):
            raise ValueError("a closed connected graph of shared registers is required")
        self.n = len(self.tables)
        used = {abs(v) for row in self.rows for v in row}
        self.names = max(used) if names is None else names
        if type(self.names) is not int or self.names < max(used):
            raise ValueError("the declared bit width must cover the received rows")
        self.padding = tuple(i for i in range(1, self.names+1) if i not in used)
        self.crossed, self.coeff = set(), {}
        self.offset = [0]*self.n
        for e in self.graph.edges:
            (v,j), (w,k) = self.graph.uses[e]
            crossed, a, b = edge_frames(self.tables[v].frames[j], self.tables[w].frames[k])
            if crossed:
                self.crossed.add(e)
            for u, slot, (sign, shift) in ((v,j,a), (w,k,b)):
                self.coeff[u,e] = port_sign(slot)*sign
                self.offset[u] += port_sign(slot)*shift
        self.chords = sorted(set(self.graph.edges)-set(self.graph.pivot.values()))
        aligned = len(self.graph.edges)-len(self.crossed)
        self.error_bounds = [(6, 32**(6*aligned)*F(53,64)**self.n)]
        self._forest()
        self._quotient_bounds()
        self.suffix_counts = None

    def _forest(self, excluded=()):
        self.owner, self.signs, self.pivot, self.order = {}, {}, {}, []
        self.roots = []
        for root in range(self.n):
            if root in self.owner:
                continue
            group = len(self.roots)
            self.roots.append(root)
            self.owner[root], self.signs[root] = group, 1
            queue = [root]
            for v in queue:
                for w, e in self.graph.adj[v].items():
                    if w in self.owner or e in self.crossed or e in excluded:
                        continue
                    self.owner[w] = group
                    self.signs[w] = -self.signs[v]*self.coeff[v,e]*self.coeff[w,e]
                    self.pivot[w] = e
                    queue.append(w)
            self.order.extend(queue)
        self.free = sorted(set(self.graph.edges)-set(self.pivot.values()))
        constants = [0]*len(self.roots)
        self.contributions = []
        for v in self.order:
            constants[self.owner[v]] += self.signs[v]*self.offset[v]
        for e in self.free:
            points = self.graph.uses[e]
            # Constants for tree edges have already survived elimination. For free
            # edges retain the original four signed digit contributions instead.
            (v,j), (w,k) = points
            _, a, b = edge_frames(self.tables[v].frames[j], self.tables[w].frames[k])
            for (u,slot), (_,shift) in zip(points, (a,b)):
                constants[self.owner[u]] -= self.signs[u]*port_sign(slot)*shift
            values = []
            for d in DIGITS:
                delta = [0]*len(self.roots)
                for u,slot in points:
                    delta[self.owner[u]] += self.signs[u]*port_sign(slot)*self.tables[u].frames[slot][d]
                values.append(tuple(x % 4 for x in delta))
            self.contributions.append(tuple(values))
        self.target = tuple(-x % 4 for x in constants)

    def _quotient_bounds(self):
        neighbors = [set() for _ in self.roots]
        simple = True
        for e in self.crossed:
            (v,_), (w,_) = self.graph.uses[e]
            u, t = self.owner[v], self.owner[w]
            if u == t:
                simple = False
                continue
            if t in neighbors[u]:
                simple = False
            neighbors[u].add(t)
            neighbors[t].add(u)
        degrees = {len(ns) for ns in neighbors}
        if simple and len(degrees) == 1 and (d := degrees.pop()) >= 3:
            a = F(1, 1 << ((d+1)//2-1))
            base = a**(2*d)*(2*(1+1/a)**d-1)
            self.error_bounds.append((2*d, base**len(self.roots)))
        # The irregular inequality needs only three distinct remaining neighbors.
        remaining = set(range(len(neighbors)))
        queue = [v for v in remaining if len(neighbors[v]) < 3]
        for v in queue:
            remaining.remove(v)
            for w in neighbors[v] & remaining:
                neighbors[w].remove(v)
                if len(neighbors[w]) == 2:
                    queue.append(w)
        if remaining:
            removed = len(self.roots)-len(remaining)
            self.error_bounds.append((7, (1 << (7*removed))*F(107,128)**len(remaining)))

    def _error_at_most(self, radius):
        return any(bound <= radius**power for power,bound in self.error_bounds)

    def tree_trial(self, digits):
        values = self._finish(zip(self.chords, digits, strict=True), self.graph.order, self.graph.pivot)
        root = self.tables[self.graph.order[0]]
        residue = sum(port_sign(j)*root.frames[j][values[e]] for j,e in enumerate(root.ports)) % 4
        return None if residue else values

    def signed_independent_sum(self):
        """Exact all-crossed correction numerator for finite checks or enumeration."""
        if len(self.crossed) != len(self.graph.edges):
            raise ValueError("the cubic independent-set formula needs all edges crossed")
        total = 0
        for mask in range(1 << self.n):
            sites = {v for v in self.graph.order if mask >> v & 1}
            if any(sites.intersection(self.graph.adj[v]) for v in sites):
                continue
            sign = (-1)**(sum(self.offset[v] for v in sites) % 2)
            for v in set(self.graph.order)-sites:
                angle = 2*self.offset[v] + sum(self.coeff[v,e]*(1 if w in sites else -1)
                                                for w,e in self.graph.adj[v].items())
                if angle % 8 in (3,5):
                    sign = -sign
            total += sign << len(sites)
        return total

    def component_elimination(self, order=None):
        from eliminating_closed_quaternary_components import QuotientElimination
        return QuotientElimination(self, order)

    def _narrow_counter(self):
        if not hasattr(self, "_bounded_counter"):
            engine = self.component_elimination()
            self._bounded_counter = engine if engine.width <= 2 else None
        return self._bounded_counter

    def draw_digits(self, rng):
        if self._error_at_most(F(15,16)):
            while True:
                values = self.tree_trial(rng.randrange(4) for _ in self.chords)
                if values is not None:
                    return values
        engine = self._narrow_counter()
        count = engine.count() if engine is not None else self.forest_count()
        if not count:
            raise ValueError("no satisfying register word")
        index = rng.randrange(count)
        return engine.unrank(index) if engine is not None else self.forest_unrank(index)

    def named_word(self, values, padding=0):
        return named_digit_word(self.registers, self.tables, self.padding, values, padding)

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.named_word(self.draw_digits(rng), rng.getrandbits(len(self.padding)))

    def count_interval(self, epsilon):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("expected a relative width in (0,1]")
        radius = epsilon/(2+epsilon)
        middle = 1 << (self.n+len(self.padding))
        if self._error_at_most(radius):
            return (1-radius)*middle, (1+radius)*middle
        engine = self._narrow_counter()
        if engine is not None:
            count = engine.count()
        elif 2*len(self.roots) <= self.n+2:
            count = self.forest_count()
        else:
            count = sum(self.tree_trial(d) is not None for d in product(DIGITS, repeat=len(self.chords)))
        count <<= len(self.padding)
        return count, count

    def physical_sampler(self, retained, *, tolerance=None):
        from completing_balanced_physical_witnesses import balanced_full_sampler
        if all(bound >= 1 for _,bound in self.error_bounds):
            engine = self._narrow_counter()
            if not (engine.count() if engine is not None else self.forest_count()):
                raise ValueError("a balanced witness completion requires a satisfiable input")
        return balanced_full_sampler(self.names, self.rows, retained, self.draw, tolerance=tolerance)
