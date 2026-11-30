"""Join a fork program to equality padding at coordinates ignored by their local tables."""

from collections import defaultdict

import networkx as nx


EQUAL = sum(1 << x for x in range(8) if x & 1 == (x >> 1) & 1)


def ignored_ports(tables):
    uses = defaultdict(list)
    for scope, mask in tables.items():
        for k, v in enumerate(scope):
            insensitive = all((mask >> x ^ mask >> (x ^ (1 << k))) & 1 == 0 for x in range(8))
            uses[v].append((scope, insensitive))
    return {v: [s for s, _ in incidence] for v, incidence in uses.items()
            if len(incidence) == 2 and all(free for _, free in incidence)}


def components(tables):
    graph = nx.Graph()
    for a, b, c in tables:
        graph.add_edges_from(((a, b), (b, c)))
    return sorted(nx.connected_components(graph), key=min)


def reroute_ignored(tables, chosen):
    """Move one of two insensitive incidences cyclically to the next selected variable."""
    chosen = tuple(chosen)
    free = ignored_ports(tables)
    replace = {free[v][1]: (v, chosen[(i+1) % len(chosen)]) for i, v in enumerate(chosen)}
    result = {}
    for scope, mask in tables.items():
        if scope in replace:
            old, new = replace[scope]
            scope = tuple(new if v == old else v for v in scope)
        if scope in result or len(set(scope)) != 3:
            raise ArithmeticError("rewiring merged two factors or two argument slots")
        result[scope] = mask
    return result


def connected_fork(tables):
    parts = components(tables)
    if len(parts) == 1:
        return tables
    ports = set(ignored_ports(tables))
    result = reroute_ignored(tables, [min(group & ports) for group in parts])
    if len(components(result)) != 1:
        raise ArithmeticError("the ignored wire rotation left separate fork components")
    return result


def easy_cycle(scopes, offset):
    if scopes < 4 or scopes % 2:
        raise ValueError("use an even padding cycle of length at least four")
    first = offset+1
    return {(first+i, first+(i+1) % scopes, first+scopes+i//2): EQUAL for i in range(scopes)}


def connected_mix(hard, pad_scopes):
    hard = connected_fork(hard)
    last = max(v for scope in hard for v in scope)
    easy = easy_cycle(pad_scopes, last)
    updated = reroute_ignored(hard | easy, (min(ignored_ports(hard)), min(ignored_ports(easy))))
    if len(components(updated)) != 1:
        raise ArithmeticError("the hard and easy scopes were disconnected")
    return hard, easy, updated
