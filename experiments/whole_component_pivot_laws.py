"""Whole compact-component odd laws, their signed overlaps and literal witness reconstruction."""

from collections import Counter

import networkx as nx

from semantic_walsh_rank import solve_equations
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def phase(row):
    return 1 ^ (sum(v < 0 for v in row) % 2)


def distinct_contacts(model):
    if model.interaction.number_of_edges() != len(model.rows):
        raise ValueError("each exterior component must use each incident pivot only once")


def overlap_law(rows, shared):
    """Canonical affine law on the named pivots obtained by eliminating uniform exterior bits."""
    shared = tuple(sorted(shared))
    pivot_bit = {p: 1 << i for i, p in enumerate(shared)}
    equations = [row for row in rows if abs(row[0]) in pivot_bit]
    if {abs(row[0]) for row in equations} != set(shared) or len(equations) != len(shared):
        raise ValueError("the overlap must be present once in this component")
    sites = sorted({abs(v) for _, a, b in equations for v in (a, b)})
    site_bit = {v: 1 << i for i, v in enumerate(sites)}
    pivots, cycles = {}, []
    for p, a, b in equations:
        external = site_bit[abs(a)] ^ site_bit[abs(b)]
        boundary, rhs = pivot_bit[abs(p)], phase((p, a, b))
        while external:
            high = external.bit_length()-1
            if high not in pivots:
                pivots[high] = external, boundary, rhs
                break
            other, mask, bit = pivots[high]
            external, boundary, rhs = external ^ other, boundary ^ mask, rhs ^ bit
        else:
            cycles.append((boundary, rhs))
    origin, free = solve_equations(cycles, len(shared))
    return shared, origin, tuple(free)


def pair_conflicts(model):
    distinct_contacts(model)
    seen, conflicts, tested = {}, [], set()
    for c in model.by_component:
        for p in model.interaction[c]:
            for d in seen.get(p, ()):
                key = d, c
                # A repeated pair is tested once, on its full shared scope.
                if key in tested:
                    continue
                tested.add(key)
                shared = model.interaction[c].keys() & model.interaction[d].keys()
                if len(shared) > 1 and overlap_law(model.by_component[c], shared) != overlap_law(
                        model.by_component[d], shared):
                    conflicts.append((c, d, tuple(sorted(shared))))
            seen.setdefault(p, []).append(c)
    return conflicts


def binary_rank(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length()-1
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)


def joint_odd_law(model, components=None, rng=None):
    """Solve or uniformly sample the joint odd fiber, and report every deficient component projection."""
    distinct_contacts(model)
    selected = tuple(model.sites) if components is None else tuple(dict.fromkeys(components))
    rows = [row for c in selected for row in model.by_component[c]]
    names = sorted({abs(v) for row in rows for v in row})
    index = {v: i for i, v in enumerate(names)}
    system = [(sum(1 << index[abs(v)] for v in row), phase(row)) for row in rows]
    solved = solve_equations(system, len(names))
    if solved is None:
        return None, None
    origin, free = solved
    deficient = {}
    for c in selected:
        sites = model.sites[c]
        mask = sum(1 << index[v] for v in sites)
        missing = len(sites)-binary_rank(v & mask for v in free)
        if missing:
            deficient[c] = missing
    if rng is not None:
        for change in free:
            if rng.randrange(2):
                origin ^= change
    return {v: (origin >> i) & 1 for v, i in index.items()}, deficient


def forest_rows(rows):
    forest, redundant = [], []
    parent = nx.utils.UnionFind()
    for row in rows:
        _, a, b = row
        u, v = abs(a), abs(b)
        if parent[u] == parent[v]:
            redundant.append(row)
        else:
            parent.union(u, v)
            forest.append(row)
    return forest, redundant


def forest_word(model):
    """Peel visible overlaps by forest rank and backfill every original site; charge dropped rows."""
    distinct_contacts(model)
    todo = set(model.by_component)
    counts = Counter(abs(p) for p, _, _ in model.rows)
    order, price = [], 0
    while todo:
        candidates = []
        for c in todo:
            overlap = [row for row in model.by_component[c] if counts[abs(row[0])] > 1]
            forest, dropped = forest_rows(overlap)
            candidates.append((len(dropped), c, forest))
        cost, c, forest = min(candidates, key=lambda item: item[:2])
        price += cost
        order.append((c, forest))
        todo.remove(c)
        counts.subtract(abs(p) for p, _, _ in model.by_component[c])
    word = {}
    for c, forest in reversed(order):
        sites = model.sites[c]
        index = {v: i for i, v in enumerate(sites)}
        eqs = [((1 << index[abs(a)]) ^ (1 << index[abs(b)]), phase((p, a, b)) ^ word[abs(p)])
               for p, a, b in forest]
        raw, _ = solve_equations(eqs, len(sites))
        word.update((v, (raw >> i) & 1) for i, v in enumerate(sites))
        for p, a, b in model.by_component[c]:
            word.setdefault(abs(p), word[abs(a)] ^ word[abs(b)] ^ phase((p, a, b)))
    failures = sum(not any(word[abs(v)] == (v > 0) for v in row) for row in model.rows)
    if failures > price:
        raise ArithmeticError("the named word exceeded its omitted-row budget")
    return word, failures, price


def model_from_rows(rows, half=15):
    model = ExteriorComponents(rows, half)
    distinct_contacts(model)
    return model


def native_forest_word(printed, half=15):
    source, decorated, mapping = recover_printed_junctions(printed)
    word, failures, price = forest_word(model_from_rows(source, half))
    return _physical_word(printed, source, decorated, mapping, word, failures), failures, price
