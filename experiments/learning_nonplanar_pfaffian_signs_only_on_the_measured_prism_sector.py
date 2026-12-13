"""Learn an affine Pfaffian correction only on the measured matching sector."""

from fractions import Fraction
from functools import partial, reduce
from itertools import combinations
from math import ceil, prod
from operator import xor

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from learning_pfaffian_signs_on_actual_matchings import crossings, solve
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneMatchingReference, edge, reduce_equations, unconditioned_ports,
)
from relative_quotient_padding import irreducible
from signed_prism_ports_as_general_perfect_matchings import feasible, recovered_rows
from toroidal_cold_clause_partition import integer_pfaffian
from witness_pencils import gf_mul


class Labels:
    """Pack GF(2^b)[GF(2)^rank] into an integer with one b-bit coordinate per label."""
    def __init__(self, n, rank):
        self.bits = (16*max(1, n)-1).bit_length()
        self.size = size = 1 << self.bits
        self.mask = size-1
        self.rank = rank
        # Find a generator for the small base field. Build scalar logarithm tables only.
        mod = irreducible(self.bits)
        for g in range(2, size):
            powers = [1]
            while True:
                y = gf_mul(powers[-1], g, mod)
                if y == 1:
                    break
                powers.append(y)
            if len(powers) == size-1:
                break
        else:
            raise ArithmeticError("no field generator")
        self.logs = [0] * size
        for j, x in enumerate(powers):
            self.logs[x] = j
        self.powers = powers * 2

    def coeff(self, x, j):
        return (x >> (j*self.bits)) & self.mask

    def augmentation(self, x):
        value = 0
        while x:
            value ^= x & self.mask
            x >>= self.bits
        return value

    def mul(self, x, y):
        if not x or not y:
            return 0
        if x == 1:
            return y
        if y == 1:
            return x
        logs, powers = self.logs, self.powers
        if self.rank == 0:
            return powers[logs[x]+logs[y]]
        if self.rank == 1:
            mask, bits = self.mask, self.bits
            a, b, c, d = x & mask, x >> bits, y & mask, y >> bits
            ac = powers[logs[a]+logs[c]] if a and c else 0
            bd = powers[logs[b]+logs[d]] if b and d else 0
            ad = powers[logs[a]+logs[d]] if a and d else 0
            bc = powers[logs[b]+logs[c]] if b and c else 0
            return (ac ^ bd) | ((ad ^ bc) << bits)
        out, i = 0, 0
        while x:
            a = x & self.mask
            if a:
                z, j = y, 0
                while z:
                    c = z & self.mask
                    if c:
                        out ^= powers[logs[a]+logs[c]] << ((i ^ j)*self.bits)
                    z >>= self.bits
                    j += 1
            x >>= self.bits
            i += 1
        return out

    def inv(self, x):
        a = self.augmentation(x)
        if not a:
            raise ValueError("nonunit in the binary label algebra")
        return self.mul(x, self.powers[(-2*self.logs[a]) % (self.size-1)])


def pfaffian_and_inverse(ring, matrix):
    """Erase a draw with singular augmentation. Otherwise only unit pivots are needed."""
    n = len(matrix)
    f = ring.mul
    a = [row.copy() for row in matrix]
    total = 1
    for i in range(0, n, 2):
        j = next((j for j in range(i+1, n) if ring.augmentation(a[i][j])), None)
        if j is None:
            return None
        a[i+1], a[j] = a[j], a[i+1]
        for row in a:
            row[i+1], row[j] = row[j], row[i+1]
        pivot = a[i][i+1]
        total = f(total, pivot)
        inv = ring.inv(pivot)
        for v, w in combinations(range(i+2, n), 2):
            delta = f(a[i][v], a[i+1][w]) ^ f(a[i][w], a[i+1][v])
            a[v][w] ^= f(delta, inv)
            a[w][v] = a[v][w]
    rows = [row + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for i in range(n):
        j = next(j for j in range(i, n) if ring.augmentation(rows[j][i]))
        rows[i], rows[j] = rows[j], rows[i]
        t = ring.inv(rows[i][i])
        base = rows[i] = [f(x, t) for x in rows[i]]
        for j in range(n):
            d = rows[j][i]
            if i != j and d:
                rows[j] = [a ^ f(d, b) for a, b in zip(rows[j], base, strict=True)]
    return total, [row[n:] for row in rows]


def binary_moments(ring, n, edges, tags, weights, crossing_pairs, target):
    """Constant, one-edge and crossing-parity moments on exactly the specified sector."""
    f = ring.mul
    a = [[0]*n for _ in range(n)]
    for (v, w), label, t in zip(edges, tags, weights, strict=True):
        a[v][w] = a[w][v] = t << (label*ring.bits)
    answer = pfaffian_and_inverse(ring, a)
    if answer is None:
        return None
    P, inverse = answer
    single = [f(a[v][w], inverse[v][w]) for v, w in edges]
    cross = 0
    for i, j in crossing_pairs:
        v, w = edges[i]
        r, s = edges[j]
        off = f(inverse[v][r], inverse[w][s]) ^ f(inverse[v][s], inverse[w][r])
        cross ^= f(single[i], single[j]) ^ f(f(a[v][w], a[r][s]), off)
    return [ring.coeff(f(P, term), target) for term in [1, *single, cross]]


def learn_sector(n, edges, labels, target, rank, failure, rng):
    """Learn Q=c+sum a_e x_e with no imposed values on other matchings."""
    ring = Labels(n, rank)
    pairs = [((bits & -bits).bit_length()-1, bits.bit_length()-1) for bits in crossings(edges)]
    d = len(edges)+1
    trials = (d + (ceil(1/failure)-1).bit_length() + 3)//4
    equations = []
    for _ in range(trials):
        weights = [rng.getrandbits(ring.bits) for _ in edges]
        values = binary_moments(ring, n, edges, labels, weights, pairs, target)
        if values is None:
            continue
        for bit in range(ring.bits):
            row = sum(((x >> bit) & 1) << j for j, x in enumerate(values[:-1]))
            equations.append((row, values[-1] >> bit & 1))
    return solve(d, equations)


class BadLearnedCount(ArithmeticError):
    """A bad probabilistic fit is allowed to affect only the learning error event."""


class MeasuredCounts:
    def __init__(self, graph, labels, target, rank, fit, weights=None):
        self.graph = graph
        self.edges = sorted(edge(u, v) for u, v in graph.edges)
        self.target, self.rank = target, rank
        self.labels = labels
        self.weights = weights if weights is not None else dict.fromkeys(self.edges, 1)
        self.negative = {e for i, e in enumerate(self.edges, 1) if fit >> i & 1}
        self.constant = fit & 1
        self.total = self.count(())

    def count(self, prefix):
        """Factor out the forced pairs, including the permutation to put them first."""
        first = [v for pair in prefix for v in pair]
        if len(set(first)) != len(first) or any(pair not in self.weights for pair in prefix):
            return 0
        tail = sorted(set(self.graph) - set(first))
        order = first + tail
        sign_bit = self.constant ^ (sum(u > v for u, v in combinations(order, 2)) % 2)
        sign_bit ^= sum(e in self.negative for e in prefix) % 2
        target = self.target ^ reduce(xor, (self.labels[e] for e in prefix), 0)
        n = len(tail)
        index = {v: i for i, v in enumerate(tail)}
        total = 0
        for c in range(1 << self.rank):
            matrix = [[0] * n for _ in range(n)]
            for e in self.edges:
                u, v = e
                if u not in index or v not in index:
                    continue
                i, j = index[u], index[v]
                weight = self.weights[e]
                if (e in self.negative) ^ ((c & self.labels[e]).bit_count() % 2):
                    weight = -weight
                matrix[i][j], matrix[j][i] = weight, -weight
            twist = sign_bit ^ ((target & c).bit_count() % 2)
            total += (-1 if twist else 1) * integer_pfaffian(matrix)
        value, rem = divmod(total, 1 << self.rank)
        if rem or value < 0:
            raise BadLearnedCount("inconsistent signed integer count")
        return value * prod(self.weights[e] for e in prefix)

    def unrank(self, index):
        live = set(self.graph)
        prefix = []
        ways = self.total
        if not 0 <= index < ways:
            raise IndexError("matching index out of range")
        while live:
            v = min(live)
            choices = [edge(v, w) for w in self.graph[v] if w in live]
            counts = [self.count(prefix + [e]) for e in choices]
            if sum(counts) != ways:
                raise BadLearnedCount("inconsistent child counts")
            for e, ways in zip(choices, counts, strict=True):
                if index < ways:
                    prefix.append(e)
                    live.difference_update(e)
                    break
                index -= ways
            else:
                raise BadLearnedCount("missing live matching branch")
        if reduce(xor, (self.labels[e] for e in prefix), 0) != self.target:
            raise BadLearnedCount("wrong terminal parity")
        return {v: w for x, y in prefix for v, w in ((x, y), (y, x))}


def corrected_graph(graph, labels, target, rank, failure, rng):
    """Actual PortGraph uses consecutive integer vertices in construction order."""
    if set(graph) != set(range(len(graph))):
        raise ValueError("the learned order needs consecutive vertices")
    if not feasible(graph):
        raise EmptyShore("no unconstrained perfect matching")
    edges = sorted(edge(u, v) for u, v in graph.edges)
    fit = learn_sector(len(graph), edges, [labels[e] for e in edges], target, rank, failure, rng)
    if fit is None:
        raise ValueError("no affine crossing correction for the measured sector")
    return fit, MeasuredCounts(graph, labels, target, rank, fit)


class CorrectedShore:
    def __init__(self, law, old, logical, *, failure, rng, limit):
        self.n, self.old = law.n, old
        self.tables, roots, self.constraints = recovered_rows(law, old, logical)
        self.ports, self.constant = unconditioned_ports(self.tables, roots)
        self.graph = self.ports.graph
        labels, target, self.rank = reduce_equations(self.graph, self.ports.taps, self.constraints)
        if limit is None:
            limit = (len(self.graph) + len(self.tables)).bit_length()
        if type(limit) is not int or limit < 0 or self.rank > limit:
            raise ValueError("extra parity rank exceeds the sector budget")
        self.fit, self.model = corrected_graph(self.graph, labels, target, self.rank, failure, rng)
        if not self.model.total:
            raise EmptyShore("no positive count in the learned sector")

    def mass(self, _=None):
        return self.constant * self.model.total

    def draw(self, _, rng):
        mate = self.model.unrank(rng.randrange(self.model.total))
        values = self.ports.values(mate)
        word = self.old
        for i, table in enumerate(self.tables):
            x = tuple(values[r] for r in table.roots)
            word |= rng.choice(table.words[x]) << (self.n+12*i)
        return word


class CorrectedReference(PlaneMatchingReference):
    """One joint error event for both learned signs and all subsequent unrankings."""
    def __init__(self, reader, pins, observations, rng, *, epsilon=Fraction(1, 100),
                 weight=None, limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        self.epsilon = Fraction(epsilon)
        if not 0 < self.epsilon < 1:
            raise ValueError("expected TV error strictly between zero and one")
        self.shore_type = partial(CorrectedShore, failure=self.epsilon/2, rng=rng, limit=limit)
        self.alarm = False
        try:
            ReceivedMatchingReference.__init__(self, reader, pins, self.observations, weight=weight)
        except (BadLearnedCount, EmptyShore):
            # On the surviving-ground promise this can only happen on learning error.
            self.alarm = True
        self.g = 0 if self.alarm else sum(s.mass() for s in self.shores)

    def logical_draw(self, rng):
        if not self.alarm:
            try:
                return self.choose_logical(rng, None)
            except BadLearnedCount:
                self.alarm = True
        return self.fiber.uniform_logical(rng)


def learned_matching_pair(printed, pins, observations, query, rng, *,
                          epsilon=Fraction(1, 100), limit=None):
    model = CorrectedReference(NumberedCyclicSAT(printed), pins, observations, rng,
                               epsilon=epsilon, limit=limit)
    if model.fiber.logical_count * model.law.q > 1:
        raise ValueError("the uniform two-trial bound does not hold")
    return model.draw_pair(query, rng)
