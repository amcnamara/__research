"""Unweighted simple-graph counts. See Liu and Meng, arXiv:2610.26803v1, §§3–5.

The large-case sampler uses exact rational coins (expected polynomial bit cost).
The proved polynomial mixing times are much larger than practical time scales.
"""

from fractions import Fraction
from itertools import combinations
from math import ceil, isqrt, prod

import networkx as nx


def ordered(i, j):
    return (i, j) if i < j else (j, i)


def coin(probability, rng):
    return probability >= 1 or rng.randrange(probability.denominator) < probability.numerator


def virtual_divisor(n):
    return 10**8 * (n + 1)**4


def complete_weights(n, weights):
    """Max–min transitive closure, followed by the virtual weight in (4.1)."""
    bound = {e: max(Fraction(1), a) for e, a in weights.items()}
    for k in range(n):
        for i, j in combinations((v for v in range(n) if v != k), 2):
            path = min(bound[ordered(i, k)], bound[ordered(k, j)])
            bound[i, j] = max(bound[i, j], path)
    divisor = virtual_divisor(n)
    return bound, {e: a + bound[e] / divisor for e, a in weights.items()}


def exchange_cycles(first, second):
    difference = nx.Graph()
    difference.add_edges_from(first ^ second)
    return tuple(frozenset(ordered(i, j) for i, j in difference.subgraph(nodes).edges())
                 for nodes in nx.connected_components(difference))


def switch_pair(matching, edge, other, alternate):
    i, j = edge
    k, l = other
    if alternate:
        k, l = l, k
    return (matching - {edge, other}) | {ordered(i, k), ordered(j, l)}


def update_pair(high, low, upper_weights, lower_weights, rng):
    """A symmetric proposal with Metropolis acceptance at neighboring levels."""
    proposal = rng.randrange(3)
    if proposal == 0:
        return high, low
    if proposal == 1:
        first, second = rng.sample(sorted(high), 2)
        new_high = switch_pair(high, first, second, rng.getrandbits(1))
        new_low = low
    else:
        cycles = exchange_cycles(high, low)
        if not cycles:
            return high, low
        cycle = rng.choice(cycles)
        new_high, new_low = high ^ cycle, low ^ cycle
    ratio = Fraction(1)
    for old, new, weights in ((high, new_high, upper_weights), (low, new_low, lower_weights)):
        ratio *= prod(weights[e] for e in new - old)
        ratio /= prod(weights[e] for e in old - new)
    return (new_high, new_low) if coin(ratio, rng) else (high, low)


def marked_sample(n, bound, completed, stages, precision, rng):
    """One independent endpoint of the replicated chain, then virtual-edge marks."""
    divisor = virtual_divisor(n)
    capacity = 2 * divisor * 4**stages
    cap = Fraction(1)
    levels = []
    while True:
        levels.append({e: min(cap, divisor * a) for e, a in completed.items()})
        if cap >= capacity:
            break
        cap *= Fraction(n + 1, n)
    top = len(levels) - 1
    copies = 32 * (10 * n)**80 * (divisor + 1)**9
    updates = top * copies**2 + copies
    log_inverse = n * copies * (top + 1) * ((2 * n * divisor).bit_length() + 2 * stages + 2)
    steps = ceil(Fraction(8 * updates * (log_inverse + precision + 2), 3))
    initial = frozenset((i, i + 1) for i in range(0, n, 2))
    states = {}
    for _ in range(steps):
        if rng.getrandbits(1):
            continue
        update = rng.randrange(updates)
        if update < copies:
            permutation = rng.sample(range(n), n)
            states[0, update] = frozenset(ordered(i, j) for i, j in
                                          zip(permutation[::2], permutation[1::2], strict=True))
            continue
        level, pair = divmod(update - copies, copies**2)
        high, low = divmod(pair, copies)
        u, v = (level + 1, high), (level, low)
        states[u], states[v] = update_pair(states.get(u, initial), states.get(v, initial),
                                             levels[level + 1], levels[level], rng)
    matching = states.get((top, 0), initial)
    virtual = frozenset(e for e in matching if coin(bound[e] / (divisor * completed[e]), rng))
    return matching, virtual


def rebalance(n, estimates):
    """Round the new vertex scale multipliers upwards on the grid (5.6)."""
    scales = [Fraction(2)] * n
    for i in range(n):
        needed = max(estimates[ordered(i, j)] / scales[j] for j in range(n) if i != j)
        scales[i] = next(Fraction(2)**k for k in range(-13, 2) if Fraction(2)**k >= needed)
    return scales


def update_estimates(n, real, cooled, holes):
    """Convert empirical means to the next ratio and the scale correction."""
    divisor = virtual_divisor(n)
    ratio = min(Fraction(1), max(Fraction(1, 2), cooled / max(real, Fraction(1, 4))))
    scale = divisor / max(cooled, Fraction(1, 8))
    estimates = {e: min(Fraction(3), Fraction(1, 4096) + scale * z) for e, z in holes.items()}
    return ratio, rebalance(n, estimates)


def annealed_count(graph, relative, failure, rng):
    """Liu–Meng (5.1)–(5.6) on a feasible unweighted simple graph."""
    graph = nx.convert_node_labels_to_integers(graph)
    n = len(graph)
    count = prod(range(1, n, 2))
    if graph.number_of_edges() == n * (n - 1) // 2:
        return count
    allowed = frozenset(ordered(i, j) for i, j in graph.edges())
    edges = tuple(combinations(range(n), 2))
    divisor = virtual_divisor(n)
    multiplier = Fraction(n, n + 1)
    stages = 1
    while n**(n // 2) * multiplier**stages > relative / 32:
        stages += 1
    tolerance = min(Fraction(1, 4096 * 100 * divisor), relative / (1000 * stages))
    log_failure = ceil(2 * stages * (len(edges) + 2) / failure).bit_length()
    samples = ceil(2 * log_failure / tolerance**2)
    precision = ceil(2 / tolerance).bit_length()
    scales = [Fraction(1, isqrt(n - 1))] * n
    for stage in range(stages):
        cold = multiplier**stage
        weights = {(i, j): scales[i] * scales[j] * (1 if (i, j) in allowed else cold)
                   for i, j in edges}
        bound, completed = complete_weights(n, weights)
        real = cooled = Fraction(0)
        holes = dict.fromkeys(edges, Fraction(0))
        for _ in range(samples):
            matching, virtual = marked_sample(n, bound, completed, stages, precision, rng)
            if not virtual:
                real += 1
                cooled += multiplier**len(matching - allowed)
            elif len(virtual) == 1:
                edge, = virtual
                holes[edge] += multiplier**len(matching - virtual - allowed) / bound[edge]
        ratio, adjustment = update_estimates(n, real / samples, cooled / samples,
                                             {e: v / samples for e, v in holes.items()})
        count *= ratio
        scales = [s * x for s, x in zip(scales, adjustment, strict=True)]
    return count
