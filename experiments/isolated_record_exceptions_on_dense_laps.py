"""Separated geometric exceptions on the native cold three-lap layout."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cached_property, lru_cache
from itertools import product
from math import ceil, prod
from random import SystemRandom

from aligned_record_pins_on_dense_laps import RecordEvidenceLaps
from bounded_activity_chart_choice import rooted_sets
from dense_lap_partition_count import _accuracy, seam_average
from passive_packet_perfect_sample import coin, weighted_index


LOCAL_CAP = 100
SEPARATION = 201
EMPTY = frozenset()


def proposal_bound(size):
    return F(1, 1 << max(256, 13*size)) if size <= LOCAL_CAP else F(1, 448**size)


def unboosted_first_moment():
    # A rooted-walk bound for the underlying gas before pricing the exceptions.
    m = 256//13
    small = sum(s*36**(s-1)*31**s for s in range(1, m+1))*F(1, 1 << 256)
    r = F(36*31, 1 << 13)
    return small + r**(m+1)*((m+1)-m*r)/(36*(1-r)**2)


def rooted_first_moment():
    r = F(3125*31, 256*448)
    m = LOCAL_CAP
    return unboosted_first_moment() + F(5, 16)*r**(m+1)*((m+1)-m*r)/(1-r)**2


def separated(ports, roots, distance):
    """A bounded breadth-first search from each exceptional name."""
    for root in roots:
        seen = frontier = {root}
        for _ in range(distance-1):
            frontier = set().union(*(ports[v] for v in frontier)) - seen
            if not frontier:
                break
            if frontier & roots:
                return False
            seen = seen | frontier
    return True


class AnchoredComponents:
    """Sum short required components given the exact list of all other components."""

    def __init__(self, law, phase, records, *, cutoff=LOCAL_CAP, options=None):
        self.law, self.ports, self.baseline = law, law.ports, 8*phase
        self.roots = frozenset(v for v, p in records.items() if p != phase)
        self.cutoff = cutoff
        if not separated(self.ports, self.roots, 2*cutoff):
            raise ValueError("two short required components could touch")
        allowed = tuple(tuple(a for a in range(32) if a != self.baseline
                              and (v not in records or records[v] == a//8)
                              and not (law.full_labels[v][a][1] & law.starts))
                        for v in range(law.n))
        if options is not None:
            allowed = tuple(tuple(a for a in row if a in options[v]) for v, row in enumerate(allowed))
        self.options = allowed
        self.host = frozenset(v for v, row in enumerate(allowed) if row)
        if any(8*records[a] not in allowed[a] for a in self.roots):
            raise ValueError("every required name must allow its zero-flag singleton")

    @lru_cache(maxsize=2048)
    def support(self, piece):
        return frozenset(v for v, label in piece)

    @lru_cache(maxsize=2048)
    def neighborhood(self, piece):
        sites = self.support(piece)
        return sites.union(*(self.ports[v] for v in sites))

    @lru_cache(maxsize=2048)
    def activity(self, piece):
        labels = [self.baseline]*self.law.n
        for v, a in piece:
            labels[v] = a
        return self.law.weight(*self.law.packed(labels), "open")

    def decorations(self, sites):
        vertices = sorted(sites)
        for labels in product(*(self.options[v] for v in vertices)):
            yield tuple(zip(vertices, labels))

    @lru_cache(maxsize=256)
    def short_table(self, root):
        table = []
        for sites, _ in rooted_sets(self.ports, self.host, root, self.cutoff):
            for piece in self.decorations(sites):
                table.append((piece, self.activity(piece)))
        return tuple(table)

    def short_options(self, root, blocked):
        return ((piece, w) for piece, w in self.short_table(root)
                if not blocked.intersection(self.support(piece)))

    @lru_cache(maxsize=512)
    def short_mass(self, root, blocked):
        return sum((w for _, w in self.short_options(root, blocked)), F(0))

    def optional(self, piece):
        sites = self.support(piece)
        return (not ((self.neighborhood(piece)-sites) & self.roots)
                and (not sites & self.roots or len(sites) > self.cutoff))

    def exterior(self, state):
        covered = self.roots.intersection(v for piece in state for v, _ in piece)
        blocked = EMPTY.union(*(self.neighborhood(piece) for piece in state))
        return covered, blocked

    def mass(self, state):
        covered, blocked = self.exterior(state)
        return (prod((self.activity(p) for p in state), start=F(1))
                * prod(self.short_mass(a, blocked) for a in self.roots-covered))

    def insertion(self, state, piece):
        """Unnormalized birth odds on the space with the short components summed."""
        sites = self.support(piece)
        covered, blocked = self.exterior(state)
        if blocked & sites or not self.optional(piece):
            return F(0)
        new_blocked = blocked | self.neighborhood(piece)
        odds = self.activity(piece)
        for a in self.roots-covered:
            current = self.short_mass(a, blocked)
            if a in sites:
                odds /= current
            else:
                odds *= self.short_mass(a, new_blocked)/current
        return odds

    def restore(self, state, rng):
        labels = [self.baseline]*self.law.n
        covered, blocked = self.exterior(state)
        pieces = list(state)
        for a in sorted(self.roots-covered):
            choices, weights = zip(*self.short_options(a, blocked))
            pieces.append(choices[weighted_index(weights, rng)])
        for piece in pieces:
            for v, label in piece:
                labels[v] = label
        return labels

    def step(self, state, first, rng):
        """One rational birth/death step. Each component has a unique least root."""
        n = self.law.n
        root = rng.randrange(n)
        if root < first:
            return state
        if not rng.randrange(2):
            for piece in state:
                if piece[0][0] == root:
                    return state-{piece}
            return state
        # Force the root open in site percolation. The probability of an
        # exact explored support depends only on its size and exterior boundary.
        sites, seen, pending = {root}, {root}, [root]
        while pending:
            v = pending.pop()
            for u in sorted(self.ports[v]-seen):
                seen.add(u)
                if not rng.randrange(5):
                    sites.add(u)
                    pending.append(u)
        if min(sites) != root:
            return state
        size = len(sites)
        boundary = len(seen)-size
        envelope = proposal_bound(size)
        code = F(4**boundary, 5**(size-1+boundary)*31**size)
        if not coin(envelope/code, rng):
            return state
        labels = []
        for v in sorted(sites):
            slot = rng.randrange(31)
            if slot >= len(self.options[v]):
                return state
            labels.append((v, self.options[v][slot]))
        piece = tuple(labels)
        return state | {piece} if coin(self.insertion(state, piece)/envelope, rng) else state

    def catalog(self, first):
        """Enumerate the optional states and births for the rare finite correction."""
        candidates = []
        for root in sorted(self.host):
            if root < first:
                continue
            for sites, _ in rooted_sets(self.ports, self.host, root, self.law.n):
                if min(sites) == root:
                    candidates.extend(p for p in self.decorations(sites) if self.optional(p))
        states, seen = [EMPTY], {EMPTY}
        for state in states:
            _, blocked = self.exterior(state)
            for piece in candidates:
                if self.support(piece).isdisjoint(blocked):
                    new = state | {piece}
                    if new not in seen:
                        seen.add(new)
                        states.append(new)
        return states, candidates

    def transition(self, state, candidates):
        rates = {}
        scale = F(1, 2*self.law.n)
        for piece in state:
            rates[state-{piece}] = scale
        for piece in candidates:
            odds = self.insertion(state, piece)
            if odds:
                rates[state | {piece}] = scale*odds
        rates[state] = 1-sum(rates.values())
        return rates

    def residual_draw(self, first, steps, delta, rng):
        states, candidates = self.catalog(first)
        rates = {state: self.transition(state, candidates) for state in states}
        weights = [self.mass(state) for state in states]
        total = sum(weights)
        q = {EMPTY: F(1)}
        for _ in range(steps):
            following = defaultdict(F)
            for state, p in q.items():
                for successor, prob in rates[state].items():
                    following[successor] += p*prob
            q = following
        residual = [w/total - (1-delta)*q.get(state, 0) for state, w in zip(states, weights)]
        if min(residual) < 0 or sum(residual) != delta:
            raise ArithmeticError("residual weights violate the mixing certificate")
        return states[weighted_index(residual, rng)]

    def after_steps(self, first, steps, rng):
        state = EMPTY
        for _ in range(steps):
            state = self.step(state, first, rng)
        return state

    def exact_state(self, first, rng):
        n = self.law.n
        if first == n:
            return EMPTY
        delta = F(1, 1 << (32*n))
        steps = 4*n*(808*n+(2*n).bit_length()+1)
        if coin(delta, rng):
            return self.residual_draw(first, steps, delta, rng)
        return self.after_steps(first, steps, rng)


class IsolatedRecordLaps(RecordEvidenceLaps):
    def __init__(self, law, phase, records):
        super().__init__(law, records)
        self.phase = phase
        if phase not in range(4) or 2*sum(p == phase for p in self.records.values()) < law.n:
            raise ValueError("pin at least half the names to the baseline record")
        roots = frozenset(v for v, p in self.records.items() if p != phase)
        if not separated(law.ports, roots, SEPARATION):
            raise ValueError("exceptional records must have open-host distance at least 201")

    @cached_property
    def gas(self):
        return AnchoredComponents(self.law, self.phase, self.records)

    def direct_is_polynomial(self):
        n = self.law.n
        return 4**(n-self.k) <= max(64, n*n)

    def open_labels(self, rng):
        return self.gas.restore(self.gas.exact_state(0, rng), rng)

    def prepare_retained_sampler(self):
        if self.direct_is_polynomial():
            return self._direct_sampler()
        law = self.law

        def draw(rng):
            while True:
                labels = self.open_labels(rng)
                b, h = law.packed(labels)
                for j in range(3):
                    h ^= rng.randrange(2) << (j*law.n)
                if coin(law.weight(b, h, "printed")/law.weight(b, h, "open"), rng):
                    return b, h
        return draw

    def prepare_sampler(self):
        retained = self.prepare_retained_sampler()

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            return self.law.complete(*retained(rng), rng)
        return draw

    def partition_interval(self, epsilon):
        """Deterministic rational bounds on the full printed partition."""
        from counting_separated_conflicting_records import separated_partition_interval
        return separated_partition_interval(self, epsilon)

    def relative_partition(self, epsilon, failure=F(1, 4), rng=None):
        """Randomized relative count by optional-root vacancies and the averaged joins."""
        eps, failure = _accuracy(epsilon), F(failure)
        if not 0 < failure < 1:
            raise ValueError("failure probability must lie strictly between zero and one")
        if self.direct_is_polynomial():
            return self.direct_partition()
        rng = SystemRandom() if rng is None else rng
        gas, n = self.gas, self.law.n
        tolerance = eps/(8*(n+1))
        inverse_failure = ceil(2*(n+1)/failure)
        # Precision relative to even the smallest possible seam mean. Counts
        # use a fixed mixing time and do not require the exact residual branch.
        precision = 776 + ceil(1/tolerance).bit_length()
        steps = 4*n*(precision+(2*n).bit_length()+1)
        # Each Bernoulli estimate has multiplicative error <= tolerance except
        # with probability <= failure/(n+1), by the multiplicative Chernoff bound.
        trials = ceil(3*inverse_failure.bit_length()/tolerance**2)
        mass = F(gas.mass(EMPTY))
        for v in range(n):
            count = 0
            for _ in range(2*trials):
                state = gas.after_steps(v, steps, rng)
                count += all(piece[0][0] != v for piece in state)
            mass *= F(2*trials, max(1, count))
        # Stop after enough accepted joins. This uses O(1/p) draws when the
        # actual seam probability is p. Its uniform lower bound is 2^-774.
        successes = 8*trials
        accepted = used = 0
        while accepted < successes and used < (2*successes << 774):
            labels = gas.restore(gas.after_steps(0, steps, rng), rng)
            accepted += coin(seam_average(self.law, labels), rng)
            used += 1
        return 8*self.law.unit*mass*F(accepted, used)
