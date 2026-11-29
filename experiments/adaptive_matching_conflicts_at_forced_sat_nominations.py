"""Connected exact-five SAT parents blocking all matched-pin choices, and an optimal soft matching."""

from collections import defaultdict
from itertools import product

import networkx as nx

from independent_separating_parities_for_two_scope_sat import read_scopes, residual_cycles
from reading_signed_occurrence_counts_from_folded_sat_banks import read_weighted_original
from reading_variable_consistency_rings_from_signed_sat_clauses import minority_pin, read_ring


def forced_parent(blocks):
    if blocks < 3 or blocks % 3:
        raise ValueError("the spare-site partition uses a positive multiple of three blocks")
    rows = []
    free = []
    for k in range(blocks):
        offset = 25*k
        def add(*literals):
            rows.append(tuple((offset+abs(v))*(1 if v > 0 else -1) for v in literals))
        add(-1, -4, -7)
        for a in (1, 4, 7, 10, 13, 16, 19):
            for u, v in product((1, -1), repeat=2):
                add(-a, u*(a+1), v*(a+2))
        add(-22, 10, 13)
        add(-23, 16, 19)
        add(-24, 22, 23)
        add(-25, 22, 23)
        pairs = ((22, 24), (22, 25), (23, 24), (23, 25), (24, 25), (24, 25))
        for v, (a, b) in zip((2, 3, 5, 6, 8, 9), pairs, strict=True):
            add(-v, a, b)
        free.append([offset+v for v in (11, 12, 14, 15, 17, 18, 20, 21)])
    for i, group in enumerate(free):
        rows.append((-group[0], -group[1], -free[(i+1) % blocks][2]))
        rows.append(tuple(-v for v in group[3:6]))
    for i in range(0, blocks, 3):
        for j in (6, 7):
            rows.append(tuple(-free[k][j] for k in range(i, i+3)))
    return rows


def optimal_soft_matching(layer, counts, parent_word):
    totals, _, incident = read_scopes(counts)
    penalties = {}
    for clause in layer.clauses:
        true = [a for a in clause if parent_word[abs(a.literal)] ^ (a.literal < 0)]
        if not true:
            raise ValueError("the supplied parent word is unsatisfying")
        for a in clause:
            value = parent_word[abs(a.literal)]
            penalties[a.x] = value
            penalties[a.y] = 1-value
            penalties[a.z] = int(true == [a])
            penalties[a.t] = 0
    graph = nx.Graph()
    for v, ends in incident.items():
        a, b = ends
        graph.add_edge(a, b, weight=penalties[v], site=v)
    matching = nx.min_weight_matching(graph, weight="weight")
    if len(matching)*2 != len(totals):
        raise ValueError("the occurrence graph has no perfect matching")
    sites = {graph[a][b]["site"] for a, b in matching}
    full, _ = layer.extend(parent_word, schedule=sites)
    return sum(penalties[v] for v in sites), sites, full


def signal_preserving_schedule(system, parent_word):
    """Keep each selected signal favored. Optimize just the sole-true nominee breaks."""
    m = len(system.old)
    graph = nx.Graph()
    routes = {}
    selected = set()
    for v, ring in system.rings.items():
        for before, i in zip(ring[-1:]+ring[:-1], ring, strict=True):
            owner = i if parent_word[v] else before
            routes[i] = owner
            s, t = i//3, m+owner//3
            row = system.old[s]
            true = [k for k, lit in enumerate(row) if parent_word[abs(lit)] ^ (lit < 0)]
            if not true:
                raise ValueError("the supplied parent word is unsatisfying")
            cost = int(true == [i % 3])
            if not graph.has_edge(s, t) or cost < graph[s][t]["weight"]:
                graph.add_edge(s, t, weight=cost, occurrence=i)
            selected.add(system.sites(i)[int(bool(parent_word[v]))])
    matching = nx.min_weight_matching(graph, weight="weight")
    if len(matching) != m:
        raise ArithmeticError("the route permutation lost a clause")
    bad_nominations = []
    for s, t in matching:
        edge = graph[s][t]
        i = edge["occurrence"]
        x, y, z, _ = system.sites(i)
        v = abs(system.old[i//3][i % 3])
        selected.remove(y if parent_word[v] else x)
        selected.update((z, system.sites(routes[i])[3]))
        if edge["weight"]:
            bad_nominations.append(z)
    return selected, sorted(bad_nominations)


# Each digit chooses an occurrence within one old clause. Each five-digit cycle
# indexes the occurrences of its variable in the original clause order.
BASE_BREAKS = (
    "00000200020222022212022202221212121211200000100210"
    "00101211101101220221222122120001020202220220222221"
    "0211012112212222120012000"
)
BASE_CYCLES = (
    "32401 31240 41203 23401 31420 21304 43201 13024 41302 42301 43120 32041 43210 03412 42031 "
    "12430 14230 43012 21034 24310 31042 03142 30241 42130 20341 32401 12304 12340 34201 41203 "
    "21304 23401 04213 21034 13402 41023 20143 43201 40213 41032 23104 02413 12043 31240 23140 "
    "20314 03124 43120 43120 40312 23401 03124 20314 43201 40231 01243 43201 30214 21043 04231 "
    "40321 13042 32014 14230 41032 41203 12034 12340 43012 04123 02341 04312 43120 20341 14230"
).split()


def occurrence_lists(rows):
    occurrences = defaultdict(list)
    for j, row in enumerate(rows):
        for k, literal in enumerate(row):
            occurrences[abs(literal)].append(3*j+k)
    return occurrences


def base_clause(j, blocks):
    if j < 39*blocks:
        return j % 117
    if j < 41*blocks:
        return 117+(j-39*blocks) % 6
    return 123+(j-41*blocks) % 2


def calibrated_orders(rows, blocks):
    base = occurrence_lists(forced_parent(3))
    orders = {}
    for v, occurrences in occurrence_lists(rows).items():
        name = (v-1) % 75+1
        lifted = {3*base_clause(i//3, blocks)+i % 3: i for i in occurrences}
        orders[v] = [lifted[base[name][int(k)]] for k in BASE_CYCLES[name-1]]
    return orders


def calibrated_schedule(system, blocks):
    selected = {system.sites(i)[0] for ring in system.rings.values() for i in ring}
    before = {i: ring[j-1] for ring in system.rings.values() for j, i in enumerate(ring)}
    for j in range(len(system.old)):
        i = 3*j + int(BASE_BREAKS[base_clause(j, blocks)])
        x, _, z, _ = system.sites(i)
        selected.remove(x)
        selected.add(z)
        selected.add(system.sites(before[i])[3])
    return selected


def face_unit_word(rows):
    """Read forced faces and unit clauses, then satisfy disjoint residual clauses."""
    holes = defaultdict(set)
    for row in rows:
        ordered = sorted(row, key=abs)
        scope = tuple(map(abs, ordered))
        holes[scope].add(sum((a < 0) << j for j, a in enumerate(ordered)))
    word = {}
    for scope, excluded in holes.items():
        for k, v in enumerate(scope):
            for bit in (0, 1):
                if all(h in excluded for h in range(8) if h >> k & 1 == bit):
                    if v in word and word[v] == bit:
                        raise ValueError("contradictory forced faces")
                    word[v] = 1-bit
    active = list(rows)
    while True:
        remaining = []
        grew = False
        for row in active:
            if any(abs(a) in word and word[abs(a)] ^ (a < 0) for a in row):
                continue
            free = tuple(a for a in row if abs(a) not in word)
            if not free:
                raise ValueError("the forced assignments violate an original clause")
            if len(free) == 1:
                word[abs(free[0])] = int(free[0] > 0)
                grew = True
            else:
                remaining.append(free)
        active = remaining
        if not grew:
            break
    seen = set()
    for row in active:
        scope = set(map(abs, row))
        if seen.intersection(scope):
            raise ValueError("the residual original clauses share an unforced site")
        seen.update(scope)
        word[abs(row[0])] = int(row[0] > 0)
    return {v: word.get(v, 0) for scope in holes for v in scope}


def native_forced_word(printed):
    source, relations, original, counts = read_weighted_original(printed)
    layer = read_ring(counts)
    word, _ = layer.extend(face_unit_word(layer.old))
    raw = {}
    for label, (_, witnesses) in zip(original.scope_choices(word, relations), relations, strict=True):
        raw.update(witnesses[label])
    return source.lift(raw)


def scope_wise_matching_pair(layer, counts, parent_word):
    """Construct two perfect matchings and a coherent word with a favored choice at each high."""
    totals, _, ends = read_scopes(counts)
    full, _ = layer.extend(parent_word)
    protected = set()
    for clause in layer.clauses:
        for a in clause:
            protected.add(a.y if parent_word[abs(a.literal)] else a.x)
    for filler, excluded in layer.fillers:
        for k, v in enumerate(filler):
            full[v] = minority_pin(excluded, k)
    graph = nx.Graph()
    for v, scopes in ends.items():
        if v not in protected:
            low, high = sorted(scopes, key=totals.get)
            graph.add_edge(low, high, site=v)
    lows = {s for s in totals if totals[s] == 2}
    paired = nx.algorithms.bipartite.maximum_matching(graph, top_nodes=lows)
    if paired.keys() != totals.keys():
        raise ArithmeticError("the alternate-signal route lost a scope")
    omit = {graph[s][paired[s]]["site"] for s in lows}
    pair = (set(), set())
    for cycle in residual_cycles(ends, omit):
        for i, (v, _, _) in enumerate(cycle):
            pair[i % 2].add(v)
    return full, pair
