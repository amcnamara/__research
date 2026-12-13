"""Intersect neighborhoods at adjacent hits to propose full units."""
from collections import defaultdict
from global_moment_test_for_a_prescribed_cubic_syndrome import pin_tests
from modular_transport_from_three_diagonal_bits import EmptyTable
from one_residue_direction_from_disconnected_groups_of_sites import join
from shared_integer_from_numbered_cubic_tables import moments
from shuffled_diagonal_supports_of_shared_demands import candidates
from signs_and_capacities_from_overlapping_token_lists import (
    reachable, recover as capacity,
)


def intersections(arcs, active, equations):
    """A proposal only. All ordinary unit rows and both budgets are checked."""
    adj, implies = {}, {}
    copies = defaultdict(list)
    for u, role in active.items():
        hit = reachable(arcs, 2*u+1)
        adj[u] = frozenset(v//2 for v in hit if not v%2 and v//2 in active
                           and active[v//2][1] != role[1])
        implies[u] = {v//2 for v in hit if v%2 and active.get(v//2) == role}
        if adj[u]:
            copies[role, adj[u]].append(u)
    # Collapse distinct labels with the same role and conflict set. Their
    # masses are used together only through checked binary implications.
    shadow = {}
    groups = {}
    for part in copies.values():
        rep = min(part)
        groups[rep] = part
        for u in part:
            shadow[u] = rep
    reduced = {u: frozenset(shadow[v] for v in adj[u]) for u in groups}
    closed = {u: reduced[u] | {u} for u in groups}
    choices = set()
    for u, near in reduced.items():
        for v in near:
            if u < v:
                common = closed[u] & closed[v]
                if len(common) >= 3:
                    choices.add(common)
    proposals = set()
    for common in choices:
        if len({active[v][1] for v in common}) != len(common):
            continue
        if all(common <= closed[v] for v in common):
            proposals.add(tuple(sorted(common)))
    rows = []
    for group in sorted(proposals):
        row = []
        for u in group:
            available = set(groups[u])
            for v in groups[u]:
                available.intersection_update(implies[v])
            if not available:
                return ()
            x = min(available)
            for v in groups[u]:
                if x != v and v in implies[x]:
                    equations.add({v: 1, x: -1})
            row.append((active[x][1], x))
        rows.append(tuple(sorted(row)))
    return tuple(rows)


def recover(tables, ids, length, stats=None):
    return capacity(tables, ids, length, stats, row_finder=intersections)


def trial(tables, length, stats):
    if tables is None:
        stats['reason'] = 'binary'
        return False
    fields = None
    try:
        for ids in candidates(tables):
            info = stats[ids] = {}
            proof = recover(tables, ids, length, info)
            if proof is None:
                continue
            if fields is None:
                fields = {q: moments(tables, q) for q in (3,5)}
            result = join(proof, {q: p.on(ids) for q, p in fields.items()})
            if result is None:
                continue
            info.update(bounds=proof.bounds, results=result)
            if not result[2]:
                stats['reason'] = 'no common total'
                return False
    except EmptyTable:
        stats['reason'] = 'inconsistent field'
        return False
    return True


def read(matrix, syndrome, marker, budget, stats):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, label) in layouts(matrix, syndrome, marker, budget):
        log = stats[layout] = {0: {}, 1: {}}
        length = max(map(max, tensor))+1
        live = [b for b in (0, 1) if trial(pin_tests(tensor, label, b), length, log[b])]
        if len(live) == 1:
            return live[0]
    return None
