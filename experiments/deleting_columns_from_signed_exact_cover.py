"""Find exceptional columns of a width-three signed incidence from the public rows."""

from collections import Counter, defaultdict
from itertools import product

import networkx as nx

from balanced_incidence_projective_packing import (
    balanced_incidence, forbidden_cycle, integral_cover, padded_packing_word, propagate, signed_incidence,
)
from cubic_source_contractions import pins_within, signing
from signed_degree_factor_prediction import UnsupportedPackets


def block_obstructions(rows, excluded):
    """Return one mixed-block branching set and the signed edges in inconsistent two-entry blocks."""
    graph = nx.Graph()
    for i, row in enumerate(rows, 1):
        graph.add_edges_from((-i, abs(v)) for v in row if abs(v) not in excluded)
    blocks = [nodes for nodes in nx.biconnected_components(graph) if len(nodes) > 2]
    cyclic = nx.Graph()
    for nodes in blocks:
        cyclic.add_edges_from(graph.subgraph(nodes).edges)
    # A simple cycle using an internal vertex of a degree-two path traverses the entire path.
    # Degrees count all cyclic blocks, so an articulation shared with other cycles stays distinct.
    representatives = {v: v for v in cyclic if v > 0}
    paths = cyclic.subgraph(v for v in cyclic if cyclic.degree(v) == 2)
    for nodes in nx.connected_components(paths):
        cols = [v for v in nodes if v > 0]
        if cols:
            chosen = min(cols)
            representatives.update((v, chosen) for v in cols)

    pair_edges, branch = [], None
    for nodes in blocks:
        cols = sorted(v for v in nodes if v > 0)
        restricted = [tuple(v for v in rows[-r-1] if abs(v) in nodes) for r in sorted(nodes) if r < 0]
        if all(len(row) == 2 for row in restricted):
            edges = [(abs(a), abs(b), 1 ^ int(a < 0) ^ int(b < 0)) for a, b in restricted]
            if signing(cols, edges) is None:
                pair_edges.extend(edges)
            continue
        compact = {v: j for j, v in enumerate(cols, 1)}
        matrix = [tuple(compact[abs(v)] if v > 0 else -compact[-v] for v in row)
                  for row in restricted]
        cycle = forbidden_cycle(matrix, len(cols))
        if cycle is not None:
            local = tuple(sorted({representatives[cols[j-1]] for j in cycle[1]}))
            if branch is None or (len(local), local) < (len(branch), branch):
                branch = local
    return branch, pair_edges


def column_deletions(rows, size, budget, width):
    """Return a verified TU deletion set, or None when the bounded search finds none."""
    if budget < 0 or width < 1:
        raise ValueError("expected nonnegative deletion budget and positive branching width")
    pending = [frozenset()]
    while pending:
        deleted = pending.pop()
        left = budget-len(deleted)
        branch, edges = block_obstructions(rows, deleted)
        if branch is not None:
            if left and len(branch) <= width:
                pending.extend(deleted | {v} for v in reversed(branch))
            elif left:
                # Even an arbitrarily long obstruction permits a polynomial final one-column test.
                for v in branch:
                    answer = deleted | {v}
                    residual = [tuple(a for a in row if abs(a) not in answer) for row in rows]
                    if balanced_incidence(residual, size):
                        return answer
            continue
        columns = sorted({v for a, b, _ in edges for v in (a, b)})
        index = {v: j for j, v in enumerate(columns)}
        demands = [(index[a], index[b], sign) for a, b, sign in edges]
        hits = pins_within(len(columns), demands, left)
        if hits is None:
            continue
        answer = deleted | {columns[j] for j in hits}
        residual = [tuple(v for v in row if abs(v) not in answer) for row in rows]
        if not balanced_incidence(residual, size):
            raise ArithmeticError("reported columns leave a non-TU residual")
        return answer
    return None


def residual_cover(rows, size):
    """Solve separate TU components and fill private literals directly whenever possible."""
    graph = nx.Graph()
    for row in rows:
        graph.add_node(abs(row[0]))
        graph.add_edges_from((abs(row[0]), abs(v)) for v in row[1:])
    parts = list(nx.connected_components(graph))
    owner = {v: i for i, part in enumerate(parts) for v in part}
    groups = defaultdict(list)
    for row in rows:
        groups[owner[abs(row[0])]].append(row)
    cover = dict.fromkeys(range(1, size+1), 0)
    for i, part in enumerate(parts):
        local = groups[i]
        uses = Counter(v for row in local for v in row)
        private = {v for v in part if uses[v]+uses[-v] == 1}
        values = {v: int(uses[-v] > uses[v]) for v in part}
        for row in local:
            free = [v for v in row if abs(v) in private]
            need = 1-sum(values[abs(v)] == int(v > 0) for v in row if abs(v) not in private)
            if not 0 <= need <= len(free):
                break
            for j, v in enumerate(free):
                values[abs(v)] = int((j < need) == (v > 0))
        else:
            cover.update(values)
            continue
        names = sorted(part)
        compact = {v: j for j, v in enumerate(names, 1)}
        reduced = [tuple(compact[abs(v)] if v > 0 else -compact[-v] for v in row) for row in local]
        exact = integral_cover(reduced, len(names))
        if exact is None:
            return None
        cover.update((v, exact[j]) for v, j in compact.items())
    return cover


def cover_after_deletions(rows, size, budget, width):
    forced = {}
    remaining = propagate(rows, forced)
    if remaining is None:
        return None
    deleted = column_deletions(remaining, size, budget, width)
    if deleted is None:
        raise UnsupportedPackets("no signed TU deletion certificate within the search bounds")
    cols = sorted(deleted)
    for values in product((0, 1), repeat=len(cols)):
        fixed = {**forced, **dict(zip(cols, values))}
        residual = propagate(remaining, fixed)
        if residual is None:
            continue
        candidate = residual_cover(residual, size)
        if candidate is not None:
            candidate.update(fixed)
            if not all(sum(candidate[abs(v)] == int(v > 0) for v in row) == 1 for row in rows):
                raise ArithmeticError("pinned integral point failed the original exact-one rows")
            return candidate
    return None


def deletion_core_word(rows, names, budget=None, width=5):
    rows = tuple(rows)
    instance = signed_incidence(rows, tuple(names))
    if instance is None:
        return None
    if budget is None:
        budget = instance.size.bit_length()-1 if instance.size else 0
    logical = cover_after_deletions(instance.rows, instance.size, budget, width)
    if logical is None:
        return None
    logical[0] = 0
    word = {v: logical[j] ^ flip for v, (j, flip) in instance.readout.items()}
    if not all(any(word[abs(v)] == int(v > 0) for v in row) for row in rows):
        raise ArithmeticError("deletion-based word failed the original physical clauses")
    return word


def deletion_padded_word(rows, names, budget=None, width=5):
    def core_solver(core, order):
        return deletion_core_word(core, order, budget, width)

    return padded_packing_word(rows, names, core_solver)


def predict_deletion_bit(rows, names, budget=None, width=5):
    try:
        return deletion_padded_word(rows, names, budget, width) is not None
    except ValueError:
        return False
