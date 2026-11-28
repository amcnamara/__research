"""Repair a signed ternary NAE prefix by graphic/partition matroid intersection.

Rows and opposed position pairs use the conventions of Quotient. In a connected
degree-at-most-three instance with a nonempty consistent prefix, the returned
word fails at most the prefix rank in original rows. No witness is needed there.
"""

from collections import defaultdict, deque
from itertools import combinations
from random import Random

from quotient_matching_loss_budget import Quotient, native_cost, proper_linear


def path_colors(forest, u, v):
    """Return the row labels on the unique path, or None for distinct trees."""
    parent = {u: None}
    stack = [u]
    while stack:
        vertex = stack.pop()
        if vertex == v:
            colors = []
            while vertex != u:
                vertex, color = parent[vertex]
                colors.append(color)
            return colors
        for neighbor, color in forest.get(vertex, ()):
            if neighbor not in parent:
                parent[neighbor] = (vertex, color)
                stack.append(neighbor)
    return None


def augment(options, chosen, start):
    """Cover a new row, preserving coverage of every previously chosen row."""
    forest = defaultdict(list)
    for color, (u, v, _) in chosen.items():
        forest[u].append((v, color))
        forest[v].append((u, color))

    # A color represents its released edge. An alternative either finishes the
    # augmenting path or creates a cycle whose edge colors are the next choices.
    previous = {start: None}
    queue = deque([start])
    while queue:
        color = queue.popleft()
        for edge in options[color]:
            if chosen.get(color) == edge:
                continue
            u, v, _ = edge
            cycle = path_colors(forest, u, v)
            if cycle is None:
                while True:
                    chosen[color] = edge
                    if color == start:
                        return True
                    color, edge = previous[color]
            for freed in cycle:
                if freed not in previous:
                    previous[freed] = (color, edge)
                    queue.append(freed)
    return False


def forest_repair(rows, pairs, parent_word=None, weights=None):
    """Return a compatible integer bit word and indices of unprotected rows.

    A supplied word need only satisfy untouched connected components in which
    every site has degree three. An untouched component of lower minimum degree
    has a full rainbow forest and needs no supplied word. Given nonnegative
    row weights, the rainbow forest maximizes total protected residual weight.
    All operations here are polynomial in the native representation.
    """
    pairs = tuple(pairs)
    for row in rows:
        if (len(row) != 3 or len({v for v, _ in row}) != 3
                or any(v < 0 or sign not in (0, 1) for v, sign in row)):
            raise ValueError("expected three distinct sites with binary negations")
    for j, a, b in pairs:
        if not (0 <= j < len(rows) and 0 <= a < 3 and 0 <= b < 3 and a != b):
            raise ValueError("invalid opposed-pair positions")
    if weights is not None and (len(weights) != len(rows) or not all(w >= 0 for w in weights)):
        raise ValueError("expected one nonnegative weight per row")
    if not rows:
        return 0, []
    state = Quotient(rows, pairs)
    if max(state.degree.values()) > 3:
        raise ValueError("a site has degree greater than three")

    incident = defaultdict(list)
    for j, row in enumerate(rows):
        for v, _ in row:
            incident[v].append(j)
    reached = set(state.used)
    reached.update(j for v, group in incident.items() if len(group) < 3 for j in group)
    stack = list(reached)
    while stack:
        for v, _ in rows[stack.pop()]:
            for j in incident[v]:
                if j not in reached:
                    reached.add(j)
                    stack.append(j)
    frozen = [rows[j] for j in range(len(rows)) if j not in reached]
    if frozen and (parent_word is None or native_cost(frozen, [1]*len(frozen), parent_word)):
        raise ValueError("supply a passing word for untouched degree-three components")

    # On the raw residual rows, Rado's condition gives a full rainbow forest.
    # Contracting a rank-r prefix lowers its graphic rank by at most r. Find
    # a maximum rainbow forest directly on the quotient, discarding its loops.
    options = {}
    for j in sorted(reached - state.used):
        edges = []
        for (u, su), (v, sv) in combinations(rows[j], 2):
            a, b = state.root[u], state.root[v]
            if a != b:
                parity = 1 ^ su ^ sv ^ state.offset[u] ^ state.offset[v]
                edges.append((a, b, parity))
        options[j] = edges
    chosen = {}
    omitted = []
    # Representable row sets form the Rado matroid. Its descending-weight
    # greedy order finds a maximum-weight base as well as a maximum-size one.
    order = options if weights is None else sorted(options, key=weights.__getitem__, reverse=True)
    for j in order:
        if not augment(options, chosen, j):
            omitted.append(j)
    assert len(omitted) <= state.rank

    forest = defaultdict(list)
    for a, b, parity in chosen.values():
        forest[a].append((b, parity))
        forest[b].append((a, parity))
    values = {}
    for seed in forest:
        if seed in values:
            continue
        values[seed] = 0
        stack = [seed]
        while stack:
            a = stack.pop()
            for b, parity in forest[a]:
                if b not in values:
                    values[b] = values[a] ^ parity
                    stack.append(b)
                else:
                    assert values[b] == values[a] ^ parity
    if frozen:
        for row in frozen:
            for v, _ in row:
                values[state.root[v]] = (parent_word >> v) & 1
    word = sum((values.get(root, 0) ^ state.offset[v]) << v for v, root in enumerate(state.root))
    assert state.compatible(word)
    return word, omitted


def small_controls():
    rng = Random(381035)
    checked = [0, 0]
    for _ in range(180):
        n = rng.randint(3, 8)
        sites = [v for v in range(n) for _ in range(3)]
        rows = []
        while len(set(sites)) >= 3 and rng.randrange(9):
            members = rng.sample(sorted(set(sites)), 3)
            rows.append(tuple((v, rng.randrange(2)) for v in members))
            for v in members:
                sites.remove(v)
        if not rows:
            continue
        unit = [1]*len(rows)
        parent = next((w for w in range(1 << n) if native_cost(rows, unit, w) == 0), None)
        if parent is None:
            continue
        seed = rng.randrange(1 << n)
        pairs = []
        for j, row in enumerate(rows):
            good = [(j, a, b) for a, b in combinations(range(3), 2)
                    if ((seed >> row[a][0]) ^ row[a][1] ^ (seed >> row[b][0]) ^ row[b][1]) & 1]
            if good and rng.randrange(2):
                pairs.append(rng.choice(good))
        for depth in range(len(pairs)+1):
            prefix = pairs[:depth]
            state = Quotient(rows, prefix)
            word, omitted = forest_repair(rows, prefix, parent)
            allowed = [w for w in range(1 << n) if state.compatible(w)]
            actual = [j for j, row in enumerate(rows) if native_cost([row], [1], word)]
            optimum = min(native_cost(rows, unit, w) for w in allowed)
            assert optimum <= len(actual) <= state.rank
            assert set(actual) <= set(omitted) and len(omitted) <= state.rank
            weights = [rng.randrange(15) for _ in rows]
            weighted_word, weighted_omitted = forest_repair(rows, prefix, parent, weights)
            residual_prices = [w for j, w in enumerate(weights) if j not in state.used]
            upper = sum(sorted(residual_prices, reverse=True)[:state.rank])
            charge = sum(weights[j] for j in weighted_omitted)
            assert native_cost(rows, weights, weighted_word) <= charge <= upper
            assert charge <= sum(weights[j] for j in omitted)
            checked[int(proper_linear(rows))] += 1
    assert all(checked)
    # A cycle of three committed equations has rank two. Flipping exactly
    # one equation must be rejected even though the other two form a forest.
    rows = [((0, 0), (1, 1), (3, 0)), ((1, 0), (2, 1), (4, 0)),
            ((2, 0), (0, 1), (5, 0))]
    prefix = [(j, 0, 1) for j in range(3)]
    word, omitted = forest_repair(rows, prefix)
    assert not omitted and Quotient(rows, prefix).rank == 2 and word & 7 in (0, 7)
    rows[2] = ((2, 0), (0, 0), (5, 0))
    try:
        forest_repair(rows, prefix)
    except ValueError as exc:
        assert "inconsistent" in str(exc)
    else:
        raise AssertionError("accepted inconsistent redundant equation")
    return checked


def exchange_and_component_controls():
    # The third color can enter only by displacing both earlier edges.
    first, second, third = (0, 1, 0), (1, 2, 1), (2, 3, 0)
    options = {0: [first, second], 1: [second, third], 2: [first]}
    chosen = {}
    for color in options:
        assert augment(options, chosen, color)
    assert chosen == {0: second, 1: third, 2: first}

    # All three copies are untouched and saturate the first three sites.
    row = ((0, 0), (1, 0), (2, 0))
    rows = [row, row, row, ((3, 1), (4, 0), (5, 1))]
    for pairs in ([], [(3, 0, 1)]):
        word, omitted = forest_repair(rows, pairs, parent_word=1)
        assert not omitted and native_cost(rows, [1]*len(rows), word) == 0
        for missing_or_invalid in (None, 0):
            try:
                forest_repair(rows, pairs, parent_word=missing_or_invalid)
            except ValueError as exc:
                assert "untouched" in str(exc)
            else:
                raise AssertionError("accepted an unverified saturated component")


def fano_controls():
    from quotient_matching_loss_budget import split_fano_parent

    motif = split_fano_parent()
    weights = [1] + [4]*6 + [29]
    word, omitted = forest_repair(motif, [(7, 0, 1)], weights=weights)
    assert omitted == [0] and native_cost(motif, weights, word) == 1
    for count in range(1, 8):
        rows, pairs = [], []
        for j in range(count):
            pairs.append((len(rows)+7, 0, 1))
            rows.extend(tuple((9*j+v, sign) for v, sign in row) for row in motif)
        for j in range(count-1):
            rows.append(((9*j+8, 0), (9*(j+1)+8, 1), (9*count+j, 0)))
        word, omitted = forest_repair(rows, pairs)
        assert len(omitted) == native_cost(rows, [1]*len(rows), word) == count


if __name__ == "__main__":
    nonlinear, linear = small_controls()
    exchange_and_component_controls()
    fano_controls()
    print(f"Verified {linear} linear and {nonlinear} nonlinear signed prefix cases against exact optima.")
    print("Checked dependent prefix parity, weighted loss bounds and sharp joined Fano ranks 1 through 7.")
    print("Checked an alternating path with two displacements and untouched saturated components.")
