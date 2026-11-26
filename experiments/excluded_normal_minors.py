"""Finite checks of the Möbius layouts and centroid solver in excluded-normal-minors.md."""

from collections import Counter
from dataclasses import dataclass
from itertools import chain
from random import Random


def basis(rows):
    pivots = {}
    chosen = []
    for row in rows:
        x = row
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
            chosen.append(row)
    return tuple(chosen)


def span(rows):
    result = {0}
    for row in rows:
        result |= {x ^ row for x in result}
    return result


def evaluate(bits, rows):
    """Evaluate a binary functional given by its coordinate bits."""
    return sum(((bits & row).bit_count() % 2) << i for i, row in enumerate(rows))


def dual_columns(columns):
    """Get the orthogonal row-space representation via original-column dependencies."""
    pivots = {}
    nullspace = []
    for j, column in enumerate(columns):
        x = column
        dependency = 1 << j
        while x and x.bit_length() in pivots:
            vector, combination = pivots[x.bit_length()]
            x ^= vector
            dependency ^= combination
        if x:
            pivots[x.bit_length()] = (x, dependency)
        else:
            nullspace.append(dependency)
    return [sum(((vector >> j) & 1) << k for k, vector in enumerate(nullspace))
            for j in range(len(columns))]


def mobius_columns(rank, triadic):
    tip = 1 << (rank-1)
    columns = [tip]
    for i in range(rank-1):
        current = 1 << i
        following = 1 << ((i+1) % (rank-1))
        if triadic:
            columns.extend((current, current ^ following ^ tip))
        else:
            twist = tip if i == rank-2 else 0
            columns.extend((current, current ^ tip, current ^ following ^ twist))
    return columns


def check_mobius():
    counts = Counter()
    for rank in range(3, 32):
        for triadic in (False, True):
            if triadic and rank % 2:
                continue
            columns = mobius_columns(rank, triadic)
            dual = dual_columns(columns)
            assert len(basis(columns)) == rank
            dual_rank = len(basis(dual))
            assert dual_rank + rank == len(columns)
            for i in range(1, len(columns)):
                width = len(basis(columns[:i]))+len(basis(columns[i:]))-rank
                dual_width = len(basis(dual[:i]))+len(basis(dual[i:]))-dual_rank
                assert width == dual_width and width <= 3
                counts['maximum intersection'] = max(counts['maximum intersection'], width)
                counts['prefixes'] += 1
            counts['matrices'] += 1
    return counts


@dataclass(frozen=True)
class Site:
    rows: tuple
    allowed: frozenset

    def accepts(self, assignment):
        return evaluate(assignment, self.rows) in self.allowed


def make_tree(points, rng):
    """Build a random binary tree whose leaves are exactly the completed points."""
    leaves = [{p} for p in points]
    children = [() for _ in points]
    active = list(range(len(points)))
    while len(active) > 1:
        left, right = rng.sample(active, 2)
        active.remove(left)
        active.remove(right)
        active.append(len(children))
        children.append((left, right))
        leaves.append(leaves[left] | leaves[right])
    return children, leaves


def place_sites(sites, children, leaves):
    by_node = [[] for _ in children]
    all_points = leaves[-1]
    leaf_of = {next(iter(pts)): i for i, pts in enumerate(leaves) if not children[i]}
    for site in sites:
        support = span(site.rows)-{0}
        if len(support) == 1:
            owner = leaf_of[next(iter(support))]
        else:
            candidates = []
            for i, sons in enumerate(children):
                if not sons:
                    continue
                branches = [leaves[s] for s in sons] + [all_points-leaves[i]]
                if all(2*len(support & branch) < len(support) for branch in branches):
                    candidates.append(i)
                    # Every site point in a branch lies in its normal interface.
                    for branch in branches:
                        assert support & branch <= span(all_points-branch)
            assert len(candidates) == 1
            owner = candidates[0]
        by_node[owner].append(site)
    return by_node


def coordinate_map(rows):
    """Express the span in its own independent coordinates."""
    coords = {0: 0}
    for i, row in enumerate(rows):
        coords.update({v ^ row: c | (1 << i) for v, c in coords.items()})
    return coords


def make_message(i, points, children, interfaces, local, tables):
    """Return all extendible interface words, with pointers for witness lifting."""
    out = {}
    sons = children[i]
    if not sons:
        point = points[i]
        basis_here = (point,)
    else:
        basis_here = basis(chain(interfaces[i], *(interfaces[s] for s in sons)))
    coords = coordinate_map(basis_here)
    observed = [interfaces[i], *(interfaces[s] for s in sons), *(s.rows for s in local)]
    local_rows = [tuple(coords[v] for v in group) for group in observed]
    for small_word in range(1 << len(basis_here)):
        entry, *values = [evaluate(small_word, group) for group in local_rows]
        child_states = values[:len(sons)]
        if any(state not in tables[son] for son, state in zip(sons, child_states)):
            continue
        if any(word not in site.allowed for site, word in zip(local, values[len(sons):])):
            continue
        out[entry] = tuple(child_states) if sons else small_word
    return out


def recover_leaves(i, state, tables, children, points):
    pointer = tables[i][state]
    if not children[i]:
        return {points[i]: pointer}
    recovered = {}
    for son, child_state in zip(children[i], pointer):
        recovered.update(recover_leaves(son, child_state, tables, children, points))
    return recovered


def check_layout(n, sites, rng):
    all_points = set().union(*(span(s.rows)-{0} for s in sites))
    points = sorted(all_points)
    rng.shuffle(points)
    children, leaves = make_tree(points, rng)
    interfaces = [basis(sorted(span(part) & span(all_points-part))) for part in leaves]
    owned = place_sites(sites, children, leaves)
    tables, subproblems = [], []
    counts = Counter(layouts=1)
    for site in sites:
        counts[f'rank-{len(site.rows)} sites'] += 1
        counts['empty local relations'] += not site.allowed
    counts['layouts of width at most three'] = max(map(len, interfaces)) <= 3
    ambient = range(1 << n)
    for i, sons in enumerate(children):
        message = make_message(i, points, children, interfaces, owned[i], tables)
        tables.append(message)
        below = list(owned[i])
        for son in sons:
            below.extend(subproblems[son])
        subproblems.append(below)
        # An arbitrary functional on a subtree extends to the full ambient space.
        # Evaluate the original site rows directly for the oracle in each state.
        expected = {}
        for x in ambient:
            if all(site.accepts(x) for site in below):
                state = evaluate(x, interfaces[i])
                expected.setdefault(state, []).append(x)
        assert expected.keys() == message.keys()
        for state, extensions in expected.items():
            found = recover_leaves(i, state, tables, children, points)
            assert set(found) == leaves[i]
            assert any(all((x & p).bit_count() % 2 == bit for p, bit in found.items())
                       for x in extensions)
        counts['tables'] += 1
        counts['queried states'] += 1 << len(interfaces[i])
        counts['accepted states and verified witnesses'] += len(message)
        counts['empty tables'] += not message
    counts['feasible roots'] = bool(tables[-1])
    counts['infeasible roots with nonempty local relations'] = (
        not tables[-1] and all(s.allowed for s in sites))
    return counts


def random_rows(n, size, rng):
    candidates = list(range(1, 1 << n))
    rng.shuffle(candidates)
    return basis(candidates)[:size]


def check_centroids():
    rng = Random(2788531)
    counts = Counter()
    for i in range(200):
        n = 3+i % 3
        sizes = [min(n, 4 if i % 4 == 0 else 3)]
        sizes.extend(rng.randint(1, min(n, 4)) for _ in range(rng.randint(1, 7)))
        required_example = rng.randrange(1 << n)
        sites = []
        for j, size in enumerate(sizes):
            rows = random_rows(n, size, rng)
            words = set(range(1 << size))
            if i % 13 == 0 and j == 0:
                allowed = set()
            elif (i+j) % 3 == 0:
                allowed = words - {rng.randrange(1 << size)}
            else:
                allowed = {x for x in words if rng.randrange(2)}
            if i % 4 == 1:
                allowed.add(evaluate(required_example, rows))
            sites.append(Site(rows, frozenset(allowed)))
        counts.update(check_layout(n, sites, rng))
    # Both sites are feasible alone, but on their shared direction they force
    # opposite values. Different layouts can place their centroids differently.
    opposed = [Site((1, 2, 4), frozenset(range(0, 8, 2))),
               Site((1, 2, 8), frozenset(range(1, 8, 2)))]
    for _ in range(10):
        counts.update(check_layout(4, opposed, rng))
    return counts


def check_atom_tree(rng, case):
    """Split a small star of point spaces, reattach ports, then minimize local costs."""
    import math

    chambers = [(1, 2, 4), (1, 2, 8), (2, 8, 16),
                [(), (1,), (1, 8), (1, 2)][case % 4] + (32, 64)]
    physical = [span(chamber)-{0} for chamber in chambers]
    tables = []
    for rows in chambers:
        tables.append((rows, (0,) * (1 << len(rows))))
        for _ in range(rng.randint(2, 4)):
            choices = list(span(rows)-{0})
            rng.shuffle(choices)
            local = basis(choices)[:rng.randint(1, len(rows))]
            vals = tuple(math.inf if rng.randrange(6) == 0 else rng.randint(-5, 5)
                         for _ in range(1 << len(local)))
            tables.append((local, vals))

    current = 0
    points = {0: set.union(*physical)}
    owned = {0: list(range(len(tables)))}
    edges = []
    unpeeled = set(range(len(chambers)))
    stats = Counter()
    for peeled in (0, 2, 3):
        unpeeled.remove(peeled)
        left, right = 2*len(edges)+1, 2*len(edges)+2
        sides = [span(chambers[peeled]), span(chain.from_iterable(chambers[j] for j in unpeeled))]
        port = (sides[0] & sides[1])-{0}
        raw = [set(), set()]
        for pt in sorted(points.pop(current)):
            side = rng.choice([j for j in (0, 1) if pt in sides[j]])
            raw[side].add(pt)
        assert [span(part) for part in raw] == sides
        for j, node in enumerate((left, right)):
            points[node] = raw[j] | port
            owned[node] = []
        def relocate(support):
            options = [j for j, space in enumerate(sides) if support <= space]
            side = rng.choice(options)
            assert support <= points[(left, right)[side]]
            return side
        for idx in owned.pop(current):
            side = relocate(span(tables[idx][0])-{0})
            owned[(left, right)[side]].append(idx)
        for edge in edges:
            if current in edge[:2]:
                support = span(edge[2])-{0}
                side = relocate(support)
                edge[edge.index(current)] = (left, right)[side]
                stats['old-port relocations'] += 1
                stats['relocations using a virtual point'] += not support <= raw[side]
        edges.append([left, right, basis(sorted(port))])
        current = right

    adjacency = {node: [] for node in owned}
    for a, b, port in edges:
        adjacency[a].append((b, port))
        adjacency[b].append((a, port))
    def costs_in_subtree(node, parent, incoming):
        child_messages = []
        below = list(owned[node])
        for child, child_port in adjacency[node]:
            if child == parent:
                continue
            child_cost, child_sites = costs_in_subtree(child, node, child_port)
            child_messages.append((child_port, child_cost))
            below.extend(child_sites)
        rows = basis(sorted(points[node]))
        coords = coordinate_map(rows)
        local_views = [(tuple(coords[v] for v in tables[j][0]), tables[j][1])
                       for j in owned[node]]
        local_views.extend((tuple(coords[v] for v in port), weights)
                           for port, weights in child_messages)
        in_view = tuple(coords[v] for v in incoming)
        optimum = [math.inf]*(1 << len(incoming))
        for x in range(1 << len(rows)):
            value = sum(weights[evaluate(x, view)] for view, weights in local_views)
            word = evaluate(x, in_view)
            optimum[word] = min(optimum[word], value)
        reference = [math.inf]*len(optimum)
        for full in range(1 << 7):
            value = sum(tables[j][1][evaluate(full, tables[j][0])] for j in below)
            word = evaluate(full, incoming)
            reference[word] = min(reference[word], value)
        assert reference == optimum
        stats['optimum table entries'] += len(optimum)
        stats['infeasible entries'] += sum(math.isinf(value) for value in optimum)
        return optimum, below
    _, covered = costs_in_subtree(current, None, ())
    assert sorted(covered) == list(range(len(tables)))
    return stats


def check_atom_port_tables():
    rng = Random(401823)
    stats = Counter()
    for case in range(100):
        stats.update(check_atom_tree(rng, case))
    return stats


if __name__ == '__main__':
    print('Möbius cuts', dict(check_mobius()))
    print('Centroid messages', dict(check_centroids()))
    print('Atom-tree optima', dict(check_atom_port_tables()))
