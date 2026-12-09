"""Join the measured Boolean tables, solve a ternary matching instance, and restore both native words."""

from collections import defaultdict
from functools import partial
from itertools import combinations
from struct import iter_unpack

import networkx as nx

from affine_tables_after_signed_fork_cycles import received_fork_pair
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from propagating_color_lines_on_numbered_sat_squares import forced_fork_word, forced_numbered_pair
from signed_cocircuits_on_numbered_sat_fork_planes import packed_calibrated_words


def maximal_tables(tests):
    """Intersect each nontrivial constraint with every containing maximal scope."""
    active = {}
    for scope, allowed in tests.items():
        if not allowed:
            raise ValueError("empty projected Boolean table")
        if len(scope) > 3 or len(set(scope)) != len(scope):
            raise ValueError("expected at most three distinct Boolean endpoints")
        if len(allowed) != 1 << len(scope):
            order = sorted(range(len(scope)), key=scope.__getitem__)
            names = tuple(scope[i] for i in order)
            rows = {tuple(row[i] for i in order) for row in allowed}
            active[names] = active.get(names, rows) & rows
    covered = {part for scope in active for size in range(1,len(scope)) for part in combinations(scope,size)}
    result = {}
    for scope in sorted(active.keys() - covered):
        allowed = set(active[scope])
        for size in range(1,len(scope)):
            for positions in combinations(range(len(scope)),size):
                part = tuple(scope[i] for i in positions)
                if part in active:
                    allowed = {row for row in allowed if tuple(row[i] for i in positions) in active[part]}
        if not allowed:
            raise ValueError("inconsistent joined Boolean table")
        result[scope] = allowed
    return result


def matching_bits(n, tests, record=None):
    tables = maximal_tables(tests)
    graph = nx.Graph()
    ports = defaultdict(list)
    local = {}
    for scope, allowed in tables.items():
        base = min(allowed)
        if any((sum(row)-sum(base)) % 2 for row in allowed):
            raise ValueError("a maximal table contains words of both parities")
        start = len(graph)
        for i, bit in enumerate(scope):
            port = start+i
            graph.add_node(port)
            ports[bit].append((port,base[i]))
            local[port] = scope
        for row in sorted(allowed - {base}):
            i,j = (i for i,b in enumerate(row) if b != base[i])
            graph.add_edge(start+i,start+j)

    leaves = []
    twisted = 0
    for incidences in ports.values():
        if len(incidences) > 2:
            raise ValueError("a Boolean endpoint occurs in more than two maximal tables")
        p,b = incidences[0]
        if len(incidences) == 1:
            leaf = len(graph)
            graph.add_edge(p,leaf)
            leaves.append(leaf)
            continue
        q,c = incidences[1]
        if b == c:
            graph.add_edge(p,q)
        else:
            middle = len(graph)
            graph.add_edges_from(((p,middle),(middle,q)))
            twisted += 1
    if leaves:
        if len(graph) % 2:
            leaf = len(graph)
            graph.add_node(leaf)
            leaves.append(leaf)
        graph.add_edges_from(combinations(leaves,2))

    matching = nx.max_weight_matching(graph,maxcardinality=True)
    if 2*len(matching) != len(graph):
        raise ValueError("the projected port graph has no perfect matching")
    mate = {a:b for p,q in matching for a,b in ((p,q),(q,p))}
    bits = dict.fromkeys(range(1,n+1),0)
    for bit, incidences in ports.items():
        values = {b ^ int(local.get(mate[p]) == local[p]) for p,b in incidences}
        if len(values) != 1:
            raise ArithmeticError("inconsistent matched values on a shared Boolean endpoint")
        bits[bit] = values.pop()
    if any(tuple(bits[v] for v in scope) not in allowed for scope,allowed in tests.items()):
        raise ArithmeticError("matching word violates a measured projected table")
    if record is not None:
        record.update(factors=len(tables), shared_bits=sum(len(p)==2 for p in ports.values()),
                      twisted=twisted, matching_vertices=len(graph))
    return bits


def matched_fork_word(counts, record=None):
    return forced_fork_word(counts,record,fit_tables=partial(matching_bits,record=record))


def matched_numbered_pair(printed, repetitions):
    printed = tuple(printed)
    candidate = received_fork_pair(printed,repetitions,matched_fork_word,"matched Boolean endpoint tables")
    if not max(candidate.costs):
        return candidate
    previous = forced_numbered_pair(printed,repetitions)
    return min((previous,candidate),key=lambda pair:(max(pair.costs),sum(pair.costs)))


def matched_numbered_file(path, repetitions):
    wire = PackedNative(path)
    for candidate in packed_calibrated_words(wire,{"matched Boolean endpoint tables":matched_fork_word}):
        if not max(candidate.costs):
            return candidate
    return matched_numbered_pair(iter_unpack("<iii",wire.rows),repetitions)
