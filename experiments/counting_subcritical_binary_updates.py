"""Deterministic marginal and partition bounds from cyclic binary heat-bath histories.

Sites are numbered in update order. Table entries are exact one-probabilities
indexed by little-endian neighbor bits. To count a specified Gibbs law, the
tables must be its one-site conditionals and weight must be its unnormalized
mass. Marginal bounds also apply to phase-specific stationary laws of cyclic
updates with arbitrary binary tables.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import ceil, lcm


@dataclass(frozen=True)
class UpdateMap:
    mass: Fraction
    parents: tuple
    output_mask: int


def _rational(value):
    if isinstance(value, float):
        raise TypeError("use exact rational inputs")
    return Fraction(value)


@lru_cache(maxsize=128)
def _low_masks(arity):
    """Mask of assignments with a zero in each input position."""
    size = 1 << arity
    all_bits = (1 << size) - 1
    return tuple(all_bits // ((1 << (1 << k)) + 1) for k in range(arity))


@lru_cache(maxsize=256)
def _assignment_indices(positions):
    indices = [0]
    for k in positions:
        indices += [v | (1 << k) for v in indices]
    return tuple(indices)


def _threshold_maps(table, arity):
    """Return threshold masses and truth functions in local coordinates."""
    groups = {Fraction(0): 0, Fraction(1): 0}
    for x, probability in enumerate(table):
        groups[probability] = groups.get(probability, 0) | (1 << x)
    levels = sorted(groups, reverse=True)
    mask = 0
    masses = {}
    for high, low in zip(levels, levels[1:]):
        mask |= groups[high]
        support = tuple(k for k, low_mask in enumerate(_low_masks(arity))
                        if (mask ^ (mask >> (1 << k))) & low_mask)
        if len(support) == arity:
            reduced = mask
        else:
            reduced = sum(((mask >> x) & 1) << j
                          for j, x in enumerate(_assignment_indices(support)))
        key = (support, reduced)
        masses[key] = masses.get(key, 0) + high - low
    return tuple((mass, support, mask) for (support, mask), mass in masses.items())


def _checked_pins(pins, n):
    result = dict(pins or {})
    if any(not isinstance(i, int) or not 0 <= i < n or bit not in (0, 1)
           for i, bit in result.items()):
        raise ValueError("pins must assign bits to valid site indices")
    return {i: int(bit) for i, bit in result.items()}


class CyclicBinaryUpdates:
    def __init__(self, neighbors, probabilities, pins=None):
        self.neighbors = tuple(tuple(row) for row in neighbors)
        self.n = len(self.neighbors)
        self.probabilities = tuple(tuple(_rational(p) for p in row) for row in probabilities)
        if not self.n or len(self.probabilities) != self.n:
            raise ValueError("expected one update table per site in a nonempty schedule")
        for i, (row, table) in enumerate(zip(self.neighbors, self.probabilities)):
            if any(not isinstance(j, int) or not 0 <= j < self.n or j == i for j in row):
                raise ValueError("neighbors must be other sites of the schedule")
            if len(set(row)) != len(row) or len(table) != 1 << len(row):
                raise ValueError("each distinct named neighbor needs one input bit")
            if any(not 0 <= p <= 1 for p in table):
                raise ValueError("update probabilities must be in [0,1]")
        self._install_pins(_checked_pins(pins, self.n))

    def _install_pins(self, pins, previous=None):
        self.pins = pins
        added = set(pins) - set(previous.pins) if previous is not None else set(pins)
        actions = []
        compiled = {}
        for i, (row, table) in enumerate(zip(self.neighbors, self.probabilities)):
            if i in pins:
                actions.append((UpdateMap(Fraction(1), (), pins[i]),))
                continue
            if previous is not None and added.isdisjoint(row):
                actions.append(previous.actions[i])
                continue
            free = tuple(k for k, j in enumerate(row) if j not in pins)
            parents = tuple(row[k] for k in free)
            if len(free) < len(row):
                fixed = sum(pins[j] << k for k, j in enumerate(row) if j in pins)
                table = tuple(table[fixed | x] for x in _assignment_indices(free))
            if table not in compiled:
                compiled[table] = _threshold_maps(table, len(free))
            actions.append(tuple(UpdateMap(mass, tuple(parents[k] for k in support), mask)
                                 for mass, support, mask in compiled[table]))
        self.actions = tuple(actions)
        self.mean_reads = tuple(sum(a.mass * len(a.parents) for a in row) for row in actions)
        self.max_mean_reads = max(self.mean_reads)
        self.degree = max(len(a.parents) for row in actions for a in row)

    def with_pins(self, pins):
        """Condition the original heat baths on additional, compatible fixed bits."""
        extra = _checked_pins(pins, self.n)
        if any(self.pins[i] != extra[i] for i in self.pins.keys() & extra.keys()):
            raise ValueError("new pins conflict with existing evidence")
        model = object.__new__(type(self))
        model.neighbors, model.probabilities, model.n = self.neighbors, self.probabilities, self.n
        model._install_pins({**self.pins, **extra}, previous=self)
        return model

    def node_cap(self, tolerance):
        """Cap bounding unfinished histories using one- or two-generation read means."""
        tolerance = _rational(tolerance)
        if tolerance <= 0:
            raise ValueError("tolerance must be positive")
        if tolerance >= 1:
            return 0
        if self.degree == 0:
            return 1
        # If exploration survives L reads, their total number of parents is at
        # least L. Each read has conditional mean <= 1-gap and range [0,D].
        # ceil(log2(1/tol)) >= ln(1/tol); all calculations stay rational.
        log_bound = (ceil(1 / tolerance) - 1).bit_length()
        gap = 1 - self.max_mean_reads
        if gap > 0:
            return ceil(log_bound * self.degree**2 / (2 * gap**2))

        # For the read matrix A, v=1+A1 satisfies v-Av=1-A²1. Normalize
        # the lightest site to one. A surviving queue then has weight >=1.
        minimum = 1 + min(self.mean_reads)
        weights = tuple((1 + mean) / minimum for mean in self.mean_reads)
        maximum = max(weights)
        drift = min(weights[i] - sum(a.mass * sum(weights[j] for j in a.parents)
                                     for a in actions)
                    for i, actions in enumerate(self.actions))
        if drift <= 0:
            raise ValueError("automatic truncation needs uniformly subcritical one- or two-generation reads")
        # Pending weight starts at most maximum. Its change has conditional
        # drift <= -drift and range of length at most D*maximum. For a =
        # 4*drift/(D*maximum)^2, killed exponential moments contract by
        # exp(-2*drift^2/(D*maximum)^2) per read. The initial excess over a
        # surviving unit of weight costs exp(a*(maximum-1)).
        return ceil(2 * (maximum - 1) / drift
                    + log_bound * (self.degree * maximum)**2 / (2 * drift**2))

    def _root(self, site, phase):
        if not isinstance(site, int) or not 0 <= site < self.n:
            raise ValueError("invalid site")
        if phase is None:
            return site
        if not isinstance(phase, int):
            raise ValueError("phase must be an integer schedule time")
        return phase - ((phase - site) % self.n)

    def _branches(self, discard):
        """Integer branch weights on one common denominator for this enumeration."""
        retained = []
        denominator = 1
        for actions in self.actions:
            ordered = sorted(actions, key=lambda a: a.mass)
            dropped = Fraction(0)
            start = 0
            while start < len(ordered) and dropped + ordered[start].mass <= discard:
                dropped += ordered[start].mass
                start += 1
            row = ordered[start:]
            retained.append(row)
            for action in row:
                denominator = lcm(denominator, action.mass.denominator)
        rows = tuple(tuple((a.mass.numerator * (denominator // a.mass.denominator),
                            a.parents, a.output_mask) for a in row) for row in retained)
        return denominator, rows

    def _interval(self, root, cap, discard):
        if root % self.n in self.pins:
            p = Fraction(self.pins[root % self.n])
            return p, p
        if cap == 0:
            return Fraction(0), Fraction(1)
        denominator, branches = self._branches(discard)
        # Each fresh update uses the same denominator. Record finished mass at
        # its own depth and normalize once, avoiding rational sums over leaves.
        counts = ({}, {})
        stack = [((root,), (), 1)]
        while stack:
            pending, history, weight = stack.pop()
            t = pending[-1]
            depth = len(history) + 1
            for numerator, parents, mask in branches[t % self.n]:
                predecessors = tuple(t - 1 - ((t - 1 - j) % self.n) for j in parents)
                # Always process the latest pending update. Its parents are
                # earlier, and any duplicate time is a single random map.
                remaining = tuple(sorted(set(pending[:-1]).union(predecessors)))
                if remaining and depth == cap:
                    continue
                extended = history + ((t, predecessors, mask),)
                branch_weight = weight * numerator
                if remaining:
                    stack.append((remaining, extended, branch_weight))
                else:
                    values = {}
                    for time, inputs, truth in reversed(extended):
                        x = sum(values[parent] << k for k, parent in enumerate(inputs))
                        values[time] = (truth >> x) & 1
                    bucket = counts[values[root]]
                    bucket[depth] = bucket.get(depth, 0) + branch_weight

        def finished(bucket):
            total = 0
            last = 0
            for depth in sorted(bucket):
                total = total * denominator**(depth - last) + bucket[depth]
                last = depth
            return Fraction(total, denominator**last)

        return finished(counts[1]), 1 - finished(counts[0])

    def marginal_interval(self, site, max_nodes, phase=None):
        """Exact 1-probability enclosure after at most max_nodes distinct map reads.

        The endpoints credit exactly the completed dependency histories.
        A free root consumes one read, including when its map is constant.
        The phase is the last update time of the observed configuration.
        """
        if not isinstance(max_nodes, int) or max_nodes < 0:
            raise ValueError("max_nodes must be a nonnegative integer")
        return self._interval(self._root(site, phase), max_nodes, Fraction(0))

    def approximate_marginal(self, site, tolerance, phase=None):
        """Certified interval of requested absolute width for subcritical tables."""
        root = self._root(site, phase)
        tolerance = _rational(tolerance)
        if tolerance <= 0:
            raise ValueError("tolerance must be positive")
        if site in self.pins or tolerance >= 1:
            return self._interval(root, 0, Fraction(0))
        limit = self.node_cap(tolerance / 2)
        cap = 1
        while True:
            # Dropping rare threshold maps costs at most cap*discard by a
            # union bound. This can avoid branching on tiny physical effects.
            lower, upper = self._interval(root, cap, tolerance / (2 * cap))
            if upper - lower <= tolerance:
                return lower, upper
            if cap == limit:
                raise ArithmeticError("subcritical truncation bound was violated")
            cap = min(2 * cap, limit)

    def partition_interval(self, weight, epsilon):
        """Relative bounds for the pinned partition sum of a compatible positive mass.

        The weight callback accepts a full tuple in site order. For a fixed
        degree and uniform positive one- or two-generation read gap, cost is
        polynomial in input length and 1/epsilon, plus one weight evaluation.
        """
        epsilon = min(Fraction(1), _rational(epsilon))
        if epsilon <= 0:
            raise ValueError("epsilon must be positive")
        free = [i for i in range(self.n) if i not in self.pins]
        tolerance = epsilon / (8 * max(1, len(free)))
        model = self
        lower_prob = upper_prob = Fraction(1)
        for i in free:
            low, high = model.approximate_marginal(i, tolerance)
            bit = int(low + high >= 1)
            if not bit:
                low, high = 1 - high, 1 - low
            lower_prob *= low
            upper_prob *= high
            model = model.with_pins({i: bit})
        word = tuple(model.pins[i] for i in range(self.n))
        mass = _rational(weight(word))
        if mass <= 0:
            raise ValueError("the supplied mass must be positive on the selected word")
        return mass / upper_prob, mass / lower_prob
