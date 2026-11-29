"""Deterministic relative native counts and parity probabilities under arbitrary raw pins."""

from collections import Counter
from fractions import Fraction as F

from parity_scores_at_five_row_junctions import thermal_table
from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_the_warm_signed_parity_reprint import parity_surpluses
from winding_at_signed_five_row_junctions import signed_groups


class WarmParityMarginals:
    def __init__(self, clauses, decorated, activity):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated, self.t = decorated, F(activity)
        if not self.clauses or not 0 < self.t <= 1:
            raise ValueError("expected a positive activity at most one and a nonempty print")
        self.h = tuple(2*v for v in thermal_table(decorated, self.t))
        h0, h1, h2, h3 = self.h
        names, rows, scale = parity_surpluses(self.clauses)
        self.q = (h0*h2**3/(h1**3*h3))**scale
        self.names = tuple(names)
        self.edges = [(s, b) for s, b, count in rows for _ in range(count)]
        self.incident = {v: [] for v in names}
        for e, (scope, _) in enumerate(self.edges):
            for v in scope:
                self.incident[v].append(e)
        degrees = {v: len(edges) for v, edges in self.incident.items()}
        candidates = []
        for prices in ({v: 1 for v in names},
                       {v: 31 if d == 48 else 20 if d == 32 else 16 for v, d in degrees.items()}):
            totals = Counter()
            for scope, _ in self.edges:
                total = sum(prices[v] for v in scope)
                for v in scope:
                    totals[v] += total-prices[v]
            graph_bound = max(F(totals[v], prices[v]) for v in names)
            gain = (1/self.q-self.q)*graph_bound/4
            initial = max(prices.values())*max(F(d, prices[v]) for v, d in degrees.items())*(1/self.q-1)
            candidates.append((gain, initial))
        self.gain, self.initial = min(candidates)
        if self.gain >= 1:
            raise ValueError("the signed incidences do not certify the deletion recursion")

    @classmethod
    def from_received(cls, printed, activity):
        clauses, decorated, _ = recover_printed_junctions(printed)
        return cls(clauses, decorated, activity)

    def depth(self, log_error):
        tolerance = F(log_error)
        if tolerance <= 0:
            raise ValueError("positive log odds precision required")
        depth, error = 0, self.initial
        while error > tolerance:
            error *= self.gain
            depth += 1
            if depth == len(self.names):
                return depth
        return depth

    def _fix(self, model, site, value):
        for edge in self.incident[site]:
            scope, rhs = model.get(edge, self.edges[edge])
            if site in scope:
                model[edge] = tuple(v for v in scope if v != site), rhs ^ value

    def _model(self, pins):
        if not self.incident.keys() >= pins.keys() or any(x not in (0, 1) for x in pins.values()):
            raise ValueError("expected Boolean pins on raw source names")
        model = {}
        for site, bit in pins.items():
            self._fix(model, site, bit)
        return model

    def _odd(self, scope, model, depth):
        if not scope:
            return F(0)
        site, *rest = scope
        p = self._one(site, model, depth)
        if not rest:
            return p
        conditional = []
        for value in (0, 1):
            pinned = dict(model)
            self._fix(pinned, site, value)
            conditional.append(self._odd(rest, pinned, depth))
        return (1-p)*conditional[0]+p*(1-conditional[1])

    def _one(self, site, model, depth):
        if depth == 0:
            return F(1, 2)
        incident = [(e, model.get(e, self.edges[e])) for e in self.incident[site]]
        cavity = dict(model)
        self._fix(cavity, site, 0)
        odds = F(1)
        for e, (scope, rhs) in incident:
            if site not in scope:
                continue
            others = tuple(v for v in scope if v != site)
            cavity[e] = (), 0
            odd = self._odd(others, cavity, depth-1)
            want_one = 1-odd if rhs else odd
            odds *= (want_one+self.q*(1-want_one))/(1-want_one+self.q*want_one)
            cavity[e] = others, rhs ^ 1
        return odds/(1+odds)

    def probability_one(self, site, pins, log_error):
        if site not in self.incident:
            raise ValueError("unknown raw site")
        model = self._model(pins)
        if site in pins:
            return F(pins[site])
        return self._one(site, model, self.depth(log_error))

    def relative_partition(self, epsilon, pins=None):
        """Absolute physical Z in the specified raw fiber, within relative error epsilon."""
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("expected relative precision in (0,1]")
        pins = {} if pins is None else pins
        model = self._model(pins)
        free = [v for v in self.names if v not in pins]
        depth = self.depth(epsilon/(2*max(1, len(free))))
        # The probability of the zero completion times Z is its exact two-anchor section.
        truth_counts = Counter(sum(pins.get(abs(x), 0) ^ (x < 0) for x in row) for row in self.clauses)
        value = F(2)
        for j, count in truth_counts.items():
            value *= self.h[j]**count
        probability = F(1)
        for site in free:
            probability *= 1-self._one(site, model, depth)
            self._fix(model, site, 0)
        return value/probability

    def parity_failure_fraction(self, epsilon, pins=None):
        """Expected fraction of original parity-row copies that fail, to additive epsilon."""
        epsilon = F(epsilon)
        if epsilon <= 0:
            raise ValueError("expected positive additive precision")
        pins = {} if pins is None else pins
        model = self._model(pins)
        depth = self.depth(4*epsilon/3)
        total = F(0)
        for scope, corners in signed_groups(self.clauses).items():
            free = [v for v in scope if v not in pins]
            odd = self._odd(free, model, depth)
            if sum(pins.get(v, 0) for v in scope) % 2:
                odd = 1-odd
            total += corners[(0, 0, 0)]*(1-odd)+corners[(1, 1, 1)]*odd
        return 4*total/len(self.clauses)

    def ordinary_failure_fraction(self, epsilon, pins=None):
        """Mean of the actual microscopic ordinary clauses to additive epsilon."""
        from marked_temperature_response_of_native_parity_rows import parity_polynomials

        epsilon = F(epsilon)
        if epsilon <= 0:
            raise ValueError("expected positive additive precision")
        _, _, baseline, contrast = parity_polynomials(self.decorated).evaluate(self.t)
        factor = 4*(19+6*self.decorated)
        if not contrast:
            self._model({} if pins is None else pins)
            return baseline/factor
        failures = self.parity_failure_fraction(epsilon*factor/contrast, pins)
        return (baseline+contrast*failures)/factor
