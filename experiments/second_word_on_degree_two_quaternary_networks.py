"""Exact open-network draws and a polynomial second-word search on closed components."""

from collections import defaultdict
from itertools import combinations, product
from math import prod

from boolean_search_in_quaternary_additions import SWAP


class DegreeTwo:
    """A connected linear register network, with ordinary or swapped bits at each port."""

    def __init__(self, packets):
        self.packets = tuple(packets)
        if not self.packets:
            raise ValueError("empty packet graph")
        self.uses = defaultdict(list)
        self.adj = [dict() for _ in self.packets]
        for v, p in enumerate(self.packets):
            if len(set(p.ports)) != 3 or len(p.swaps) != 3:
                raise ValueError("three distinct ports and three orders required")
            for j, e in enumerate(p.ports):
                self.uses[e].append((v, j))
        self.edges, self.dangling = [], []
        for e, points in sorted(self.uses.items()):
            if len(points) == 1:
                self.dangling.append(e)
            elif len(points) == 2:
                (u, _), (v, _) = points
                if v in self.adj[u]:
                    raise ValueError("two packets share two registers")
                self.adj[u][v] = self.adj[v][u] = e
                self.edges.append(e)
            else:
                raise ValueError("register degree exceeds two")
        root = self.uses[self.dangling[0]][0][0] if self.dangling else 0
        self.parent = {root: None}
        self.pivot = {root: self.dangling[0]} if self.dangling else {}
        self.order = [root]
        for u in self.order:
            for v, e in self.adj[u].items():
                if v not in self.parent:
                    self.parent[v] = u
                    self.pivot[v] = e
                    self.order.append(v)
        if len(self.order) != len(self.packets):
            raise ValueError("connected component required")

    def solve_slot(self, vertex, edge, values):
        p = self.packets[vertex]
        j = p.ports.index(edge)
        total = 0
        for i, (e, flipped) in enumerate(zip(p.ports, p.swaps)):
            if i != j:
                digit = values.get(e, 0)
                term = SWAP[digit] if flipped else digit
                total += -term if i == 2 else term
        result = total % 4 if j == 2 else (-total) % 4
        return SWAP[result] if p.swaps[j] else result

    def valid(self, values):
        return all(self.solve_slot(v, p.ports[2], values) == values.get(p.ports[2], 0)
                   for v, p in enumerate(self.packets))

    def open_unrank(self, index):
        if not self.dangling:
            raise ValueError("an open boundary register is required")
        free = sorted(self.uses.keys()-set(self.pivot.values()))
        if not 0 <= index < 4**len(free):
            raise IndexError("open-network witness index is out of range")
        values = {e: (index >> (2*i)) & 3 for i, e in enumerate(free)}
        for v in reversed(self.order):
            values[self.pivot[v]] = self.solve_slot(v, self.pivot[v], values)
        return values

    def tree_cycles(self):
        for e in set(self.edges)-set(self.pivot.values()):
            (u, _), (v, _) = self.uses[e]
            left, right = [u], [v]
            while self.parent[left[-1]] is not None:
                left.append(self.parent[left[-1]])
            while right[-1] not in left:
                right.append(self.parent[right[-1]])
            yield left[:left.index(right[-1])+1]+right[-2::-1]

    def cycle_words(self, cycle):
        """Propagate a nonzero first digit with every register off this cycle zero."""
        edges = [self.adj[v][cycle[(i+1) % len(cycle)]] for i, v in enumerate(cycle)]
        words = []
        for first in (1, 2, 3):
            values = {edges[-1]: first}
            for v, e in zip(cycle, edges):
                values[e] = self.solve_slot(v, e, values)
            if values[edges[-1]] == first:
                words.append({e: values.get(e, 0) for e in self.uses})
        return words

    def signed_edges(self):
        """In the three nonzero colors each signed incident digit is an affine map."""
        digits = (2, 1, 3)
        coefficients = {}
        for e in self.edges:
            for v, j in self.uses[e]:
                colors = []
                for d in digits:
                    d = SWAP[d] if self.packets[v].swaps[j] else d
                    colors.append(digits.index((-d) % 4 if j == 2 else d))
                slope = (colors[1]-colors[0]) % 3
                assert all((slope*t+colors[0]) % 3 == value for t, value in enumerate(colors))
                coefficients[v, e] = slope, colors[0]
        signs = {self.order[0]: 1}
        for v in self.order[1:]:
            u, e = self.parent[v], self.pivot[v]
            signs[v] = -signs[u]*coefficients[u, e][0]*coefficients[v, e][0] % 3
        balanced = True
        weights = {}
        for e in self.edges:
            (u, _), (v, _) = self.uses[e]
            a, b = coefficients[u, e], coefficients[v, e]
            balanced &= (signs[u]*a[0]+signs[v]*b[0]) % 3 == 0
            weights[e] = (signs[u]*a[1]+signs[v]*b[1]) % 3
        return balanced, weights

    def separator_tree(self, enabled, limit):
        """Find recursive balanced separators of at most limit packet vertices."""
        neighbors = [{w for w, e in row.items() if e in enabled} for row in self.adj]

        def components(nodes):
            rest = set(nodes)
            pieces = []
            while rest:
                root = rest.pop()
                found = {root}
                stack = [root]
                while stack:
                    added = rest & neighbors[stack.pop()]
                    rest -= added
                    found |= added
                    stack.extend(added)
                pieces.append(found)
            return pieces

        def build(nodes):
            if not nodes:
                return ((), ())
            for size in range(min(limit, len(nodes))+1):
                for bag in combinations(sorted(nodes), size):
                    pieces = components(nodes-set(bag))
                    if all(2*len(g) <= len(nodes) for g in pieces):
                        children = [build(g) for g in pieces]
                        return None if None in children else (bag, tuple(children))
            return None
        return build(set(self.order))

    def separator_count(self, tree, enabled, pins):
        if tree is None:
            raise ValueError("a separator tree is required")
        values = {e: 0 for e in self.uses if e not in enabled}
        if any(e in values and d != 0 for e, d in pins.items()):
            return 0
        values.update(pins)

        def visit(node):
            bag, children = node
            new = sorted({e for v in bag for e in self.packets[v].ports if e not in values})
            total = 0
            for bits in product(range(4), repeat=len(new)):
                values.update(zip(new, bits))
                if all(self.solve_slot(v, self.packets[v].ports[2], values) == values[self.packets[v].ports[2]]
                       for v in bag):
                    total += prod(visit(c) for c in children)
            for e in new:
                del values[e]
            return total
        return visit(tree)

    def extra_word(self, *, quick_cycles=True):
        """A word outside the valid constant digits zero and one, or an exact negative."""
        refs = [{e: d for e in self.uses} for d in (0, 1)]
        refs = [ref for ref in refs if self.valid(ref)]
        if self.dangling:
            for i in range(len(refs)+1):
                value = self.open_unrank(i)
                if value not in refs:
                    return value
        if quick_cycles:
            for cycle in self.tree_cycles():
                words = self.cycle_words(cycle)
                if words:
                    return words[0]
        # Adding a single edge raises treewidth by at most one. A bounded-width
        # prefix above Thomassen's threshold already supports a proper cycle word.
        for limit in range(1, len(self.order)+1):
            for end in range(len(self.edges), -1, -1):
                enabled = set(self.edges[:end])
                tree = self.separator_tree(enabled, limit)
                if tree is None:
                    continue
                remaining = [r for r in refs if all(r[e] == 0 for e in self.uses.keys()-enabled)]
                if self.separator_count(tree, enabled, {}) <= len(remaining):
                    if end == len(self.edges):
                        return None
                    continue
                pins = {}
                for e in sorted(enabled):
                    for d in range(4):
                        pins[e] = d
                        retained = [r for r in remaining if r[e] == d]
                        if self.separator_count(tree, enabled, pins) > len(retained):
                            remaining = retained
                            break
                    else:
                        raise AssertionError("an extendible prefix has no child")
                return {e: pins.get(e, 0) for e in self.uses}
        raise AssertionError("single-bag decomposition was missed")
