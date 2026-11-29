"""Route a signed CNF through even-cycle matchings with two marked return paths."""

from collections import Counter
from itertools import product

import networkx as nx

from regular_completions_on_half_clique_permissions import factor_cycles, normalized


def bounded_occurrences(rows):
    """Give each occurrence a clone, with a directed implication cycle per variable."""
    copies = {}
    changed = []
    count = 0
    for row in rows:
        out = []
        for literal in row:
            count += 1
            copies.setdefault(abs(literal), []).append(count)
            out.append(count if literal > 0 else -count)
        changed.append(tuple(out))
    for clone in copies.values():
        if len(clone) > 1:
            for a, b in zip(clone, clone[1:] + clone[:1], strict=True):
                changed.append((-a, b, b))
    return tuple(changed), copies


class RoutedCompletion:
    """Each switch matches A_i to B_i or to B_(i+1) on a single optional cycle."""

    def __init__(self, clauses, dual=False, separate_clauses=False):
        self.rows = tuple(tuple(r) for r in clauses) or ((1, -1, 1),)
        if any(len(r) != 3 or any(type(v) is not int or not v for v in r) for r in self.rows):
            raise ValueError("expected three signed nonzero occurrences per row")
        self.dual = dual
        self.switches = {}
        self.terminals = 0

        def allocate(name, length):
            a = tuple(range(self.terminals, self.terminals + 2*length))
            self.terminals += 2*length
            b = tuple(range(self.terminals, self.terminals + 2*length))
            self.terminals += 2*length
            self.switches[name] = (a, b)
            return ([(a[i], a[i + length]) for i in range(length)],
                    [(b[i], b[i + length]) for i in range(length)])

        counts = Counter(abs(v) for r in self.rows for v in r)
        variable = {v: allocate(("variable", v), 2*h) for v, h in sorted(counts.items())}
        wired = set()
        links = []

        def join(pair1, pair2):
            assert not (set(pair1) | set(pair2)) & wired
            links.extend((left, right, 3) for left, right in zip(pair1, pair2, strict=True))
            wired.update((*pair1, *pair2))

        seen = Counter()
        boundaries = []
        previous = None
        for g, row in enumerate(self.rows):
            entries, good, bad = [], [], []
            for literal in row:
                v = abs(literal)
                a, b = variable[v]
                i = 2*seen[v]
                seen[v] += 1
                entries.append(a[i])
                good.append(b[i + int(literal > 0)])
                bad.append(b[i + int(literal < 0)])
            if previous is not None and not separate_clauses:
                join(previous, entries[0])
            join(bad[0], entries[1])
            join(bad[1], entries[2])
            left, left_out = allocate(("merge", g, 0), 2)
            right, right_out = allocate(("merge", g, 1), 2)
            root, end = allocate(("merge", g, 2), 2)
            join(good[0], left[0])
            join(good[1], left[1])
            join(good[2], right[0])
            join(left_out[1], root[0])
            join(right_out[1], root[1])
            previous = end[1]
            boundaries.append((entries[0], previous))
        first, last = boundaries[0][0], boundaries[-1][1]
        self.boundary = (*first, *last)
        boundary_pairs = boundaries if separate_clauses else [(first, last)]
        for start, target in boundary_pairs:
            wired.update((*start, *target))
        for a, b in self.switches.values():
            for side in (a, b):
                length = len(side)//2
                for v, twin in zip(side[:length], side[length:], strict=True):
                    assert (v in wired) == (twin in wired)
                    if v not in wired:
                        links.append((v, twin, 3))
        for start, target in boundary_pairs:
            marked = zip(start, target, strict=True) if dual else (start, target)
            links.extend((a, b, 2) for a, b in marked)
        assert sorted(v for a, b, _ in links for v in (a, b)) == list(range(self.terminals))
        self.n = self.terminals
        fixed = []
        self.marks = []
        for a, b, length in links:
            interior = list(range(self.n, self.n + length - 1))
            self.n += length - 1
            path = [a, *interior, b]
            fixed.extend(zip(path, path[1:]))
            if length == 2:
                self.marks.append(interior[0])
        self.forced = normalized(fixed)
        self.optional = normalized((v, b[(i+x) % len(b)]) for a, b in self.switches.values()
                                   for i, v in enumerate(a) for x in (0, 1))
        assert self.n == 2*self.terminals - len(self.marks) and not self.forced & self.optional

    def factor(self, settings):
        chosen = []
        for name, (a, b) in self.switches.items():
            offset = int(bool(settings.get(name, False)))
            chosen.extend((v, b[(i+offset) % len(b)]) for i, v in enumerate(a))
        return self.forced | normalized(chosen)

    def clause_passes(self, g, settings):
        valid = [j for j, lit in enumerate(self.rows[g])
                 if bool(settings.get(("variable", abs(lit)), False)) == (lit > 0)]
        if not valid:
            return False
        first = valid[0]
        if first < 2 and bool(settings.get(("merge", g, 0), False)) != (first == 0):
            return False
        if first == 2 and not settings.get(("merge", g, 1), False):
            return False
        return bool(settings.get(("merge", g, 2), False)) == (first < 2)

    def trace_passes(self, settings):
        """Evaluate the directed literal tests and mergers without inspecting the graph."""
        return all(self.clause_passes(g, settings) for g in range(len(self.rows)))

    def best_settings(self, assignment):
        settings = {("variable", v): bool(value) for v, value in assignment.items()}
        for g, row in enumerate(self.rows):
            good = [j for j, lit in enumerate(row) if bool(assignment.get(abs(lit), False)) == (lit > 0)]
            if not good:
                continue
            settings[("merge", g, 0)] = good[0] == 0
            settings[("merge", g, 1)] = good[0] == 2
            settings[("merge", g, 2)] = good[0] < 2
        return settings

    def settings_for(self, assignment):
        settings = self.best_settings(assignment)
        return settings if self.trace_passes(settings) else None

    def legal_reference(self):
        settings = self.settings_for({})
        if settings is None:
            return {}
        final = ("merge", len(self.rows) - 1, 2)
        settings[final] = not settings[final]
        return settings

    def half_word(self, settings):
        rings = factor_cycles(self.n, self.factor(settings))
        if any(len(r) % 2 for r in rings):
            return None
        return {v for r in rings for v in r[::2]}


def complete_with_two_candidates(n, forced, unresolved):
    """Branch only on residual even cycles longer than four, then merge short switches."""
    fixed, unknown = set(normalized(forced)), set(normalized(unresolved))
    if n % 2 or fixed & unknown or any(not 0 <= a < b < n for a, b in fixed | unknown):
        raise ValueError("expected distinct specified and unresolved pairs on an even side")
    free = [set() for _ in range(n)]
    degree = [0] * n
    for a, b in fixed:
        degree[a] += 1
        degree[b] += 1
    for e in unknown:
        for v in e:
            free[v].add(e)
    if any(len(row) > 2 for row in free):
        raise ValueError("more than two unresolved candidates at a vertex")
    todo = list(range(n))
    while todo:
        v = todo.pop()
        need = 2 - degree[v]
        if not 0 <= need <= len(free[v]):
            return None
        if free[v] and need in (0, len(free[v])):
            for e in tuple(free[v]):
                if need:
                    fixed.add(e)
                for u in e:
                    free[u].remove(e)
                    degree[u] += int(bool(need))
                    todo.append(u)
                unknown.remove(e)
    rings = nx.Graph()
    rings.add_edges_from(unknown)
    small, large = [], []
    for c in nx.cycle_basis(rings):
        if len(c) % 2:
            return None
        circuit = list(zip(c, c[1:] + c[:1], strict=True))
        alternatives = (normalized(circuit[::2]), normalized(circuit[1::2]))
        (small if len(c) == 4 else large).append(alternatives)
    for orientations in product((0, 1), repeat=len(large)):
        factor = set(fixed)
        for pair, mode in zip(large, orientations, strict=True):
            factor.update(pair[mode])
        for pair in small:
            factor.update(pair[0])
        ambient = nx.Graph()
        ambient.add_nodes_from(range(n))
        ambient.add_edges_from(factor)
        for pair in small:
            ambient.add_edges_from(pair[1])
        if any(len(component) % 2 for component in nx.connected_components(ambient)):
            continue
        while True:
            cycles = factor_cycles(n, factor)
            owner = {v: j for j, ring in enumerate(cycles) for v in ring}
            for pair in small:
                chosen = int(not pair[0] <= factor)
                first, second = pair[chosen]
                if owner[first[0]] != owner[second[0]]:
                    factor.difference_update(pair[chosen])
                    factor.update(pair[1-chosen])
                    break
            else:
                assert all(len(r) % 2 == 0 for r in cycles)
                return frozenset(factor), {v for r in cycles for v in r[::2]}
    return None
