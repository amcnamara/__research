"""Exact selection among dilute polymer gases with evaluable activities."""

from fractions import Fraction


def rooted_sets(ports, graph, root, budget):
    """Enumerate actual connected sets by growing their frontier one layer at a time."""
    layer = {frozenset((root,))}
    for size in range(1, min(budget, len(graph)) + 1):
        following = set()
        for component in layer:
            neighbors = set().union(*(ports[v] for v in component))
            boundary = (neighbors & graph) - component
            yield component, boundary
            if size < budget:
                following.update(component | {u} for u in boundary)
        if not following:
            break
        layer = following


def ratio_terms(ports, activity, graph, vertex, budget, envelope_bits=28, rounding_slope=26,
                rounding_offset=30):
    """Yield smaller ratio queries and return the dyadically rounded insertion ratio."""
    scale = 1 << (rounding_offset + rounding_slope * budget)
    total = scale
    for component, boundary in rooted_sets(ports, graph, vertex, budget):
        size = len(component)
        term = Fraction(activity(component))
        if term < 0 or term > Fraction(1, 1 << (envelope_bits * size)):
            raise ValueError("component activity exceeds the declared envelope")
        if not term:
            continue
        remaining = graph - {vertex}
        for site in sorted((component | boundary) - {vertex}):
            child = yield remaining, site, budget - size
            term /= child
            remaining = remaining - {site}
        total += (scale * term.numerator) // term.denominator
    return Fraction(total, scale)


def insertion_ratio(ports, activity, graph, vertex, budget, *, fast_decay=False):
    """Evaluate the finite recursion with an explicit stack on arbitrarily large hosts."""
    if not budget:
        return Fraction(1)
    degree = max(map(len, ports), default=0)
    if degree > 256:
        raise ValueError("the component recursion requires degree at most 256")
    if fast_decay and degree > 6:
        raise ValueError("the faster decay certificate requires degree at most six")
    if fast_decay:
        parameters = (150, 72, 96)
    else:
        parameters = (40, 30) if degree > 64 else (28, 26)
    stack = [ratio_terms(ports, activity, graph, vertex, budget, *parameters)]
    value = None
    while stack:
        try:
            remaining, site, child_budget = stack[-1].send(value)
        except StopIteration as finished:
            value = finished.value
            stack.pop()
            continue
        if child_budget:
            stack.append(ratio_terms(ports, activity, remaining, site, child_budget, *parameters))
            value = None
        else:
            value = Fraction(1)
    return value


def partition_bounds(ports, activity, budget, *, fast_decay=False):
    """Bracket the gas count by adjoining every vertex to its remaining suffix."""
    if fast_decay and max(map(len, ports), default=0) > 6:
        raise ValueError("the faster decay certificate requires degree at most six")
    radius_bits = 90+64*budget if fast_decay else 26+14*budget
    radius = Fraction(1, 1 << radius_bits)
    if not budget:
        return Fraction(1), (1 + radius) ** len(ports)
    graph = frozenset(range(len(ports)))
    lower = upper = Fraction(1)
    for vertex in range(len(ports)):
        value = insertion_ratio(ports, activity, graph, vertex, budget, fast_decay=fast_decay)
        lower *= max(1, value - radius)
        upper *= value + radius
        graph = graph - {vertex}
    return lower, upper


def cumulative_bounds(masses):
    total_lo, total_hi = map(sum, zip(*masses))
    prefix_lo = prefix_hi = 0
    for lo, hi in masses:
        prefix_lo += lo
        prefix_hi += hi
        yield (prefix_lo / (prefix_lo + total_hi - prefix_hi),
               prefix_hi / (prefix_hi + total_lo - prefix_lo))


def choose_chart(ports, activities, prefactors, rng, *, fast_decay=False):
    """Draw i with weight prefactors[i] * gas_partition(i).

    The simple undirected host has maximum degree 64. Each callback takes a
    connected frozenset C and returns an exact rational in [0, 2**(-28*len(C))].
    With fast_decay the degree is at most six and the envelope is 2**(-150*len(C)).
    The RNG supplies fair binary digits through randrange(2).
    """
    graph = tuple(frozenset(neighbors) for neighbors in ports)
    if fast_decay and max(map(len, graph), default=0) > 6:
        raise ValueError("the faster decay certificate requires degree at most six")
    for v, row in enumerate(graph):
        if len(row) > 64 or v in row or any(
            not 0 <= u < len(graph) or v not in graph[u] for u in row
        ):
            raise ValueError("expected a simple undirected host of maximum degree 64")
    scales = tuple(map(Fraction, prefactors))
    callbacks = tuple(activities)
    if not scales or len(scales) != len(callbacks) or min(scales) <= 0:
        raise ValueError("each chart needs an activity and a positive rational prefactor")
    if len(scales) == 1:
        return 0

    digits = prefix = 0
    last_budget = -1
    offset, slope = (90, 64) if fast_decay else (26, 14)
    while True:
        prefix = 2 * prefix + rng.randrange(2)
        digits += 1
        # m*radius <= 2**(-digits-4), with m = host size.
        budget = max(0, (digits + len(graph).bit_length() + 4 - offset + slope-1) // slope)
        if budget != last_budget:
            masses = []
            for callback, scale in zip(callbacks, scales):
                lower, upper = partition_bounds(graph, callback, budget, fast_decay=fast_decay)
                masses.append((scale * lower, scale * upper))
            cumulative = tuple(cumulative_bounds(masses))
            last_budget = budget
        unit = 1 << digits
        previous_upper = 0
        for i, (lower, upper) in enumerate(cumulative):
            if prefix >= unit * previous_upper and prefix + 1 <= unit * lower:
                return i
            previous_upper = upper


def check():
    from itertools import combinations
    from math import prod
    from random import Random

    ports = tuple(frozenset(u for u in range(6) if abs(v-u) == 1 or abs(v-u) == 5)
                  for v in range(6))
    graph = frozenset(range(len(ports)))
    activities = tuple(
        (lambda c, a=a: Fraction(1, (1 << (28 * len(c))) * (1 + (sum(c) + a) % 4)))
        for a in (0, 1, 3)
    )
    prefactors = (1, 3, 2)
    all_sets = [frozenset(c) for k in range(7) for c in combinations(graph, k)]

    def parts(occupied):
        result = []
        while occupied:
            found = {min(occupied)}
            while True:
                more = occupied & set().union(*(ports[u] for u in found))
                if more <= found:
                    break
                found |= more
            result.append(frozenset(found))
            occupied = occupied - found
        return result

    components = {s: parts(s) for s in all_sets}
    masses, checks = [], 0
    for callback, scale in zip(activities, prefactors):
        exact = {s: sum(prod(callback(c) for c in components[t])
                        for t in all_sets if t <= s) for s in all_sets}
        masses.append(scale * exact[graph])
        for s in all_sets:
            for v in s:
                ratio = exact[s] / exact[s - {v}]
                for budget in (0, 1, 2, 3):
                    estimate = insertion_ratio(ports, callback, s, v, budget)
                    assert abs(estimate - ratio) <= Fraction(1, 1 << (26 + 14 * budget))
                    checks += 1
        for budget in (0, 1, 2, 3):
            lo, hi = partition_bounds(ports, callback, budget)
            assert lo <= exact[graph] <= hi

    class Digits:
        def __init__(self, point):
            self.remainder = point

        def randrange(self, end):
            assert end == 2
            digit, self.remainder = divmod(2 * self.remainder, 1)
            return int(digit)

    thresholds = [sum(masses[:i])/sum(masses) for i in (1, 2)]
    points = [Fraction(v, 131) for v in range(1, 131)]
    points.extend(t + sign * Fraction(1, 1 << p)
                  for t in thresholds for p in (24, 41, 57) for sign in (-1, 1))
    for point in points:
        assert choose_chart(ports, activities, prefactors, Digits(point)) == sum(
            t <= point for t in thresholds)
    assert choose_chart((), (lambda c: 0,), (1,), Random(73)) == 0
    print(f"Verified {checks} rounded ratios, 12 partition enclosures and "
          f"{len(points)} chart choices against direct enumeration.")


if __name__ == "__main__":
    check()
