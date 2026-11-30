"""Acquire named matching routes and a local choice at each high from a signed SAT ring."""

from collections import Counter, defaultdict
from dataclasses import dataclass

import networkx as nx

from adaptive_matching_conflicts_at_forced_sat_nominations import face_unit_word
from identifying_left_queries_from_opposite_folded_banks import NativeQueryBanks
from independent_separating_parities_for_two_scope_sat import read_scopes
from reading_variable_consistency_rings_from_signed_sat_clauses import read_ring
from recovering_original_clauses_from_repeated_query_evaluations import marked_relations, recover_original


def acquire_parent(rows):
    graph = nx.Graph()
    for a, b, c in rows:
        graph.add_edge(abs(a), abs(b))
        graph.add_edge(abs(b), abs(c))
    components = {v: i for i, names in enumerate(nx.connected_components(graph)) for v in names}
    parts = defaultdict(list)
    for row in rows:
        parts[components[abs(row[0])]].append(row)
    word = {}
    for clauses in parts.values():
        for value in (0, 1):
            if all(any(value ^ (a < 0) for a in row) for row in clauses):
                word.update((abs(a), value) for row in clauses for a in row)
                break
        else:
            word.update(face_unit_word(clauses))
    return word


@dataclass(frozen=True)
class Route:
    source: int
    destination: int
    signal: int
    spare: int
    sole: bool


def named_routes(layer, geometry, parent):
    totals, _, ends = geometry
    filler = {v: j for j, (s, _) in enumerate(layer.fillers) for v in s}
    routes = {}
    for j, row in enumerate(layer.clauses):
        true = {a.z for a in row if parent[abs(a.literal)] ^ (a.literal < 0)}
        if not true:
            raise ValueError("an original clause has no true literal")
        for a in row:
            signal = a.y if parent[abs(a.literal)] else a.x
            link, = (s for s in ends[signal] if totals[s] == 2)
            spare, = (v for v in link if v in filler)
            routes[a.z] = Route(j, filler[spare], signal, spare, true == {a.z})
    return routes


def route_matching(routes, size, omit=()):
    graph = nx.Graph()
    for z, route in routes.items():
        if z in omit:
            continue
        a, b = route.source, size+route.destination
        if not graph.has_edge(a, b) or (route.sole, z) < graph[a][b]["rank"]:
            graph.add_edge(a, b, weight=int(route.sole), rank=(route.sole, z))
    matching = nx.min_weight_matching(graph, weight="weight")
    if len(matching) != size:
        raise ArithmeticError("the regular clause-to-filler route graph lost a perfect matching")
    return {graph[a][b]["rank"][1] for a, b in matching}


def raw_matching(routes, breaks):
    schedule = {r.signal for r in routes.values()}
    for z in breaks:
        route = routes[z]
        schedule.remove(route.signal)
        schedule.update((z, route.spare))
    return schedule


@dataclass
class ScopePolicy:
    schedules: tuple
    switched: set
    labels: dict
    sole_breaks: int

    def product_choices(self, original, relations):
        return product_choices_from_corners(self.labels, original, relations)


def product_choices_from_corners(labels, original, relations):
    incident = defaultdict(list)
    for s in labels:
        for v in s:
            incident[v].append(s)
    chosen = []
    for axes, (_, feasible) in zip(original.local_axes, relations, strict=True):
        names = {abs(a) for _, a in axes}
        scopes = {s for v in names for s in incident[v] if names.issuperset(s)}
        if len(scopes)*3 != len(names) or {v for s in scopes for v in s} != names:
            raise ValueError("the named axes do not partition into the recovered raw scopes")
        bits = {v: labels[s] >> k & 1 for s in scopes for k, v in enumerate(s)}
        label, = (y for y in feasible if all(y[k] == bits[abs(a)] ^ (a < 0) for k, a in axes))
        chosen.append(label)
    return chosen


def choose_by_scope(counts, switch_cap=None):
    if switch_cap is not None and switch_cap < 0:
        raise ValueError("the scope-switch budget must be nonnegative")
    layer = read_ring(counts)
    parent = acquire_parent(layer.old)
    geometry = read_scopes(counts)
    totals, _, ends = geometry
    routes = named_routes(layer, geometry, parent)
    first_breaks = route_matching(routes, len(layer.clauses))
    other_breaks = route_matching(routes, len(layer.clauses), omit=first_breaks)
    schedule = raw_matching(routes, first_breaks), raw_matching(routes, other_breaks)
    full, _ = layer.extend(parent, schedule=schedule[0])
    labels = {s: sum(full[v] << k for k, v in enumerate(s)) for s in totals}
    sole = sorted(z for z in first_breaks if routes[z].sole)
    limit = len(sole) if switch_cap is None else switch_cap
    switched = set()
    for j, z in enumerate(sole):
        high, = (s for s in ends[z] if totals[s] == 3)
        if j < limit:
            switched.add(high)
        else:
            # Keep the primary pin at this high. Its NAE still names its sole true literal.
            labels[high] ^= 1 << high.index(z)
    return ScopePolicy(schedule, switched, labels, len(sole))


def policy_from_bank_supports(supports, switch_cap=None):
    relations, union = marked_relations(supports)
    original = recover_original(relations, union)
    policy = choose_by_scope(Counter(original.clauses), switch_cap)
    raw = {}
    for label, (_, witnesses) in zip(policy.product_choices(original, relations), relations, strict=True):
        raw.update(witnesses[label])
    return raw, policy


def native_scope_policy(printed, *, switch_cap=None):
    source = NativeQueryBanks.read(printed, support_only=True)
    raw, policy = policy_from_bank_supports(source.supports, switch_cap)
    native, lost = source.lift_with_loss(raw)
    return native, lost, policy
