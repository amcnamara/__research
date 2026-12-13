"""Bounded integer choices from small cuts of recovered prime tables.

No assigned demands, graph, switches, seam locations or digit labels are inputs
to solve(). A missing word is inconclusive. The promise uses prime thirteen.
"""
from functools import partial
from itertools import product

from compressed_public_address_on_a_verified_sat_assignment import Selector
from recover_a_public_pair_from_five_parallel_planes import center
from recover_noncentral_prime_offsets_from_received_signed_dependencies import (
    finish_flow, flow, network, normalize,
)
from recovering_prime_labels_from_partial_public_tables import coordinates


def connected_sets(adj):
    """Enumerate connected sets on one through four vertices."""
    layer = {frozenset([v]) for v in range(len(adj))}
    for size in range(1, 5):
        yield from layer
        if size < 4:
            layer = {S | {w} for S in layer for i in S for w in adj[i] if w not in S}


def force(edges, demand):
    adj = [[] for _ in demand]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    # Order the two possible values by absolute value. Variables are lifts,
    # so a binary implication refers to a genuine numerical divergence.
    values = [sorted((i for i in range(-8, 9) if (i-x) % 13 == 0), key=abs)
              for x in demand]
    unknown = {v for v, choices in enumerate(values) if len(choices) == 2}
    adj_imp = {(v, i): set() for v in unknown for i in range(2)}
    for S in connected_sets(adj):
        live = sorted(S & unknown)
        if len(live) > 2:
            continue
        cap = 2*sum(w not in S for v in S for w in adj[v])
        fixed = sum(values[v][0] for v in S-unknown)
        for bits in product(range(2), repeat=len(live)):
            if abs(fixed+sum(values[v][i] for v, i in zip(live, bits))) <= cap:
                continue
            if not live:
                return None
            a, b = live[0], live[-1]
            i, j = bits[0], bits[-1]
            adj_imp[a, i].add((b, 1-j))
            adj_imp[b, j].add((a, 1-i))

    def ruled_out(v, i):
        stack, seen = [(v, i)], {(v, i)}
        while stack:
            x = stack.pop()
            for y in adj_imp[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return (v, 1-i) in seen

    for v in unknown:
        vals = [x for i, x in enumerate(values[v]) if not ruled_out(v, i)]
        if not vals:
            return None
        values[v] = vals
    return values


def lift_flow(edges, demand):
    values = force(edges, demand)
    if values is None:
        return None
    if (1 << sum(len(v) == 2 for v in values)) > 2*len(values):
        return None
    for y in product(*values):
        z = flow(edges, list(y))
        if z is not None:
            return z
    return None


def acquired(clauses):
    chart = coordinates(clauses, retain=center, normalize=partial(normalize, minimum=13))
    if chart is None or chart[0] != 13:
        return None
    graph = network(13, chart[-1], len(chart[1]))
    return None if graph is None else (chart, *graph)


def solve(clauses):
    clauses = tuple(map(tuple, clauses))
    image = acquired(clauses)
    if image is None:
        return None
    chart, edges, demand = image
    offsets = lift_flow(edges, demand)
    return None if offsets is None else finish_flow(clauses, chart, offsets)


def proposal(clauses, sign):
    if sign not in (0, 1):
        raise ValueError("public mark")
    clauses = tuple(map(tuple, clauses))
    word = solve(clauses)
    return None if word is None else Selector(word, clauses, sign)
