"""Deterministic partition intervals for dense triangle laps with separated conflicting pins."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil

from dense_lap_partition_count import _accuracy, endpoint_names, seam_average
from isolated_record_exceptions_on_dense_laps import AnchoredComponents, EMPTY
from repeated_connectors_on_the_physical_grid import exp_interval
from truncating_physical_cycle_scores import marked_log_series, subsets


def dependency_graph(gas):
    """Join explicit sites that may constrain the same short root component."""
    rows = [set(neighbors) & gas.host for neighbors in gas.ports]
    for root in gas.roots:
        ball = frontier = {root}
        for _ in range(gas.cutoff):
            frontier = set().union(*(gas.ports[v] for v in frontier)) - ball
            if not frontier:
                break
            ball = ball | frontier
        touched = ball & gas.host
        for v in touched:
            rows[v].update(touched - {v})
    return tuple(map(frozenset, rows))


class OpenRecordSeries:
    def __init__(self, gas):
        self.gas = gas
        self.background = gas.mass(EMPTY)

    def coefficient_of_support(self, sites):
        """Normalized weight for exactly these sites in explicit components."""
        gas = self.gas
        todo = set(sites)
        parts = []
        while todo:
            root = min(todo)
            connected = frontier = {root}
            while frontier:
                frontier = (set().union(*(gas.ports[v] for v in frontier)) & todo) - connected
                connected = connected | frontier
            parts.append(sorted(connected))
            todo.difference_update(connected)
        vertices = sorted(sites)
        total = F(0)
        for labels in product(*(gas.options[v] for v in vertices)):
            chosen = dict(zip(vertices, labels))
            pieces = frozenset(tuple((v, chosen[v]) for v in part) for part in parts)
            if all(gas.optional(piece) for piece in pieces):
                total += gas.mass(pieces)
        return total / self.background

    def coefficients(self, order):
        return marked_log_series(dependency_graph(self.gas), self.coefficient_of_support,
                                 order, self.gas.host)

    def interval(self, epsilon):
        epsilon = _accuracy(epsilon)
        n = self.gas.law.n
        order = 1024 * ceil(16000 * n / epsilon).bit_length()
        if len(self.gas.host) <= order:
            mass = sum((self.coefficient_of_support(s) for s in subsets(self.gas.host)), F(0))
            exact = self.background * mass
            return exact, exact
        # Every root of the normalized partition polynomial is outside |z| <= 1.001.
        # Its at most n roots give absolute logarithmic tail <= 1000*n*(1.001)^(-order).
        partial = sum(self.coefficients(order), F(0))
        tail = epsilon / 16
        return partition_from_log(self.background, partial, tail, epsilon)


def partition_from_log(background, partial, tail, epsilon):
    """Exponentiate an enclosure for the normalized log partition with rational endpoints."""
    # log Z >= 0 in units of the empty explicit list.
    lower = max(F(0), partial - tail)
    upper = partial + tail
    pieces = max(1, ceil(upper))
    bits = ceil(1024 * pieces / epsilon).bit_length()
    while True:
        lo = background * exp_interval(lower / pieces, bits)[0] ** pieces
        hi = background * exp_interval(upper / pieces, bits)[1] ** pieces
        if hi <= (1 + epsilon) * lo:
            return lo, hi
        bits *= 2


def restored_interval(gas, records, names, payoff, epsilon, open_interval=None):
    """Recover a bounded endpoint payoff using filters that retain each safe label."""
    names = tuple(names)
    epsilon = _accuracy(epsilon)
    tolerance = epsilon / ((1 << 778) * 64 ** len(names))
    safe = {v: 8 * records[v] if v in gas.roots else gas.baseline for v in names}
    allowed = [tuple(sorted({safe[v], *gas.options[v]})) for v in names]
    if open_interval is None:
        open_interval = lambda restricted, err: OpenRecordSeries(restricted).interval(err)

    @cache
    def restricted_bounds(filters):
        options = list(gas.options)
        for v, labels in zip(names, filters):
            options[v] = tuple(a for a in options[v] if a in labels)
        child = AnchoredComponents(gas.law, gas.baseline // 8, records,
                                   cutoff=gas.cutoff, options=options)
        return open_interval(child, tolerance)

    lower = upper = F(0)
    for assignment in product(*allowed):
        chosen = dict(zip(names, assignment))
        factor = payoff(chosen)
        if not 0 <= factor <= 1:
            raise ValueError("endpoint payoff must lie between zero and one")
        if not factor:
            continue
        changed = [v for v in names if chosen[v] != safe[v]]
        for included in subsets(changed):
            filters = tuple((safe[v], chosen[v]) if v in included else (safe[v],) for v in names)
            a, b = restricted_bounds(filters)
            if (len(changed) - len(included)) % 2:
                lower -= factor * b
                upper -= factor * a
            else:
                lower += factor * a
                upper += factor * b
    return lower, upper


def separated_partition_interval(model, epsilon):
    """Absolute printed mass on the original wall-promised layout and permitted pins."""
    epsilon = _accuracy(epsilon)
    if model.direct_is_polynomial():
        exact = model.direct_partition()
        return exact, exact
    law = model.law
    lower, upper = restored_interval(model.gas, model.records, endpoint_names(law),
                                     lambda labels: seam_average(law, labels), epsilon)
    scale = 8 * law.unit
    assert 0 < lower <= upper <= (1 + epsilon) * lower
    return scale * lower, scale * upper
