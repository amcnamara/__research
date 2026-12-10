"""Compare actual positive dual gates with Boolean permanents of primal vertex deletions."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations

import networkx as nx

from check_named_hall_cuts_with_one_unmatched_pair import legal
from check_shared_negations_on_matching_products import pack
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from planar_reference_matchings_for_a_named_hall_word import (
    face_sides, planar_cut, planar_reference_failures, public_graph, punctured_obstructions,
)


def split_host():
    return ((0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 3),
            (4, 1), (4, 2), (2, 4), (4, 4))


def permanents(n, cells, universe):
    """Every packed lane is one missing graph. A positive answer uses only missing cells."""
    @cache
    def perm(rows, cols):
        if not rows:
            return universe
        i, *rest = rows
        found = 0
        for j in cols:
            found |= cells[n * i + j] & perm(tuple(rest), tuple(v for v in cols if v != j))
        return found
    return perm


def punctures(n, support):
    graph = public_graph(n, support)
    raw = [sum(1 << (n * i + j) for t, (i, j) in enumerate(support) if mask >> t & 1)
           for mask in range(1 << len(support))]
    universe = (1 << len(raw)) - 1
    on = pack(raw, n * n)
    allowed = [universe ^ v for v in on]
    perm = permanents(n, on, universe)
    rows, cols, edges = [0] * n, [0] * n, [0] * (n * n)
    stats = Counter()
    for r in range(n):
        for k in range(n):
            circuit = GateList(n * n)
            failure, blocked = punctured_obstructions(circuit, n, graph, r, k)
            assert not circuit.inversions
            values = circuit.evaluate(allowed, universe)
            keep_rows = tuple(i for i in range(n) if i != r)
            keep_cols = tuple(j for j in range(n) if j != k)
            live = perm(keep_rows, keep_cols)
            assert values[failure] == universe ^ live
            rows[r] |= live
            cols[k] |= live
            minor = graph.subgraph((*keep_rows, *(n + j for j in keep_cols)))
            if live:
                components = list(nx.connected_components(minor))
                stats['feasible split punctures'] += int(len(components) > 1)
                for component in components:
                    part = minor.subgraph(component)
                    _, sides = face_sides(part)
                    loops = {frozenset((u, v)) for u, v in part.edges if sides[u, v] == sides[v, u]}
                    assert loops == {frozenset(edge) for edge in nx.bridges(part)}
                    stats['dual loops'] += len(loops)
            for i in range(n):
                for j in range(n):
                    e = n * i + j
                    forced = 0
                    if i != r and j != k:
                        forced = on[e] & perm(tuple(u for u in keep_rows if u != i),
                                              tuple(v for v in keep_cols if v != j))
                        stats['present unusable'] += (live & on[e] & (universe ^ forced)).bit_count()
                    edges[e] |= forced
                    assert values[blocked.get(e, circuit.one)] == universe ^ forced
            stats['puncture decisions and forced cells'] += (1 + n * n) * len(raw)
    c = GateList(n * n)
    no_row, no_col, no_edge = planar_reference_failures(c, n, graph)
    values = c.evaluate(allowed, universe)
    assert not c.inversions
    for w, truth in zip(no_row + no_col + no_edge, rows + cols + edges, strict=True):
        assert values[w] == universe ^ truth
    stats['whole host marks'] = (2 * n + n * n) * len(raw)
    return stats


def gate_word(program, missing, n):
    y = [((1 << (n * n)) - 1) ^ x for x in missing]
    values = program.circuit.evaluate(pack(y, n * n), (1 << len(y)) - 1)
    choices = [sum(((values[yes] >> k) & 1) << v for v, (yes, _) in enumerate(program.vertices))
               for k in range(len(y))]
    for k, choice in enumerate(choices):
        no = sum(((values[w] >> k) & 1) << v for v, (_, w) in enumerate(program.vertices))
        assert no == (((1 << (2 * n)) - 1) ^ choice if choice else 0)
    return choices


def ranks_and_rectangles():
    n = 5
    public = split_host()
    host = sum(1 << (n * i + j) for i, j in public)
    program = planar_cut(n, public)
    initial = 2363426
    assert initial & ~host == 0
    menu = tuple(e for e in range(n * n) if not host >> e & 1)
    boards = [initial] + [initial | (1 << e) for e in menu]
    universe = (1 << len(boards)) - 1
    perm = permanents(n, pack(boards, n * n), universe)
    full = perm(tuple(range(n)), tuple(range(n)))
    words = gate_word(program, boards, n)
    count = Counter()
    all_vertices = (1 << (2 * n)) - 1
    for k, (x, actual) in enumerate(zip(boards, words, strict=True)):
        y = ((1 << (n * n)) - 1) ^ x
        rank_full = bool(full >> k & 1)
        candidates = [w for selected in combinations(range(2 * n), n + 1)
                      if legal(n, y, w := sum(1 << v for v in selected))]
        assert (actual == 0) == rank_full == (not candidates)
        if candidates:
            assert actual in candidates
        rectangle = sum(1 << i for i in range(n) if any(y >> (n * i + j) & 1 for j in range(n)))
        rectangle |= sum(1 << (n + j) for j in range(n) if any(y >> (n * i + j) & 1 for i in range(n)))
        assert rectangle == all_vertices
        count['perfect sign'] += rank_full
        count['legal named sets'] += len(candidates)
    following = initial | (1 << 4)
    assert (words[0], words[1 + menu.index(4)]) == (945, 0)
    assert len(program.circuit.ops) == 1874 and len(program.circuit.inversions) == 3
    print('single off-host additions, switches, total actual cliques', len(menu), dict(count),
          'designated boards and outputs', initial, following, 945, 0, flush=True)


def outside_paths():
    n = 5
    support = split_host()
    fixed = sum(1 << (n * i + i) for i in range(n - 1))
    program = planar_cut(n, support)
    total_reports = choices = 0
    for k in range(2, n + 1):
        cycles = ((4, *middle, 4) for middle in permutations(range(4), k - 1))
        path = next(p for p in cycles if all(e not in support for e in zip(p, p[1:])))
        arcs = tuple(zip(path, path[1:]))
        missing = [fixed | sum(1 << (n * u + v) for j, (u, v) in enumerate(arcs) if not y >> j & 1)
                   for y in range(1 << k)]
        reported = gate_word(program, missing, n)
        menus = []
        for y, x in enumerate(missing):
            permits = ((1 << (n * n)) - 1) ^ x
            words = {w for w in range(1 << (2 * n)) if legal(n, permits, w)}
            assert (reported[y] in words) if y else (not words and reported[y] == 0)
            menus.append(words)
        for y, menu in enumerate(menus[1:], 1):
            for word in menu:
                hit = [j for j, (u, v) in enumerate(arcs) if word >> u & word >> (n + v) & 1]
                assert hit and all(y >> j & 1 for j in hit)
                for j in hit:
                    child = y ^ (1 << j)
                    assert word not in menus[child] and bool(menus[child]) == bool(child)
                choices += len(hit)
            total_reports += len(menu)
        if k == 2:
            assert list(reversed(reported)) == [1008, 977, 1008, 0]
        print('variable off-host cells, all-permitted path, number of positive levels', k, path, k)
    print('all legal reports on outside arcs and their legal invalidating additions', total_reports, choices)


if __name__ == '__main__':
    stats = punctures(5, split_host())
    assert stats['feasible split punctures'] == 6 and stats['present unusable'] == 4260
    print('C4 and path, all host signs', dict(stats), flush=True)
    ranks_and_rectangles()
    outside_paths()
