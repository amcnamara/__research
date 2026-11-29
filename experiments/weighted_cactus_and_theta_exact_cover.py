"""Generate parity and pinning certificates on cactus blocks of cubic exact-cover networks."""

from collections import defaultdict

import networkx as nx

from semantic_walsh_rank import solve_equations


class CactusBlock:
    def __init__(self, graph, equalities):
        self.graph = graph.copy()
        self.equalities = set(equalities)
        if not nx.is_connected(graph) or any(d > 3 for _, d in graph.degree):
            raise ValueError("expected a connected subcubic block")
        if any((v in self.equalities) == (w in self.equalities) for v, w in graph.edges):
            raise ValueError("types must alternate across every edge")
        self.edges = list(graph.edges)
        edge_id = {frozenset(e): i for i, e in enumerate(self.edges)}
        self.ports = {v: [(edge_id[frozenset((v, w))], w) for w in graph[v]] for v in graph}
        next_id = len(self.edges)
        for v in graph:
            for _ in range(3-len(self.ports[v])):
                self.ports[v].append((next_id, None))
                next_id += 1
        self.arity = next_id-len(self.edges)
        parts, on_cycle = [], set()
        for group in nx.biconnected_components(graph):
            if len(group) <= 2:
                continue
            ring = graph.subgraph(group)
            if any(d != 2 for _, d in ring.degree) or on_cycle.intersection(group):
                raise ValueError("a biconnected component has interacting cycles")
            start = next(v for v in group if v in self.equalities)
            ordered = nx.cycle_basis(ring, root=start)[0]
            pivot = ordered.index(start)
            ordered = ordered[pivot:]+ordered[:pivot]
            terminal = [next(e for e, w in self.ports[v] if w not in group) for v in ordered]
            parts.append(("C", terminal))
            on_cycle.update(group)
        if not parts:
            raise ValueError("expected at least one cycle")
        for v in graph.nodes-on_cycle:
            parts.append(("E" if v in self.equalities else "W", [e for e, _ in self.ports[v]]))
        self.parts = parts
        self.ends = defaultdict(list)
        for i, (_, terminal) in enumerate(parts):
            for e in terminal:
                self.ends[e].append(i)

    def parity_solution(self):
        """Solve for nonscalar bridge involutions. Every exposed port has bit one."""
        bridges = {e: i for i, e in enumerate(e for e, uses in self.ends.items() if len(uses) == 2)}
        equations = []
        for kind, edges in self.parts:
            if kind == "C":
                rows = [[edges[i-1], edges[i], edges[i+1]] for i in range(0, len(edges), 2)]
            elif kind == "E":
                rows = [edges]
            else:
                rows = [[edges[0], edges[1]], [edges[1], edges[2]]]
            for row in rows:
                mask = sum(1 << bridges[e] for e in row if e in bridges)
                equations.append((mask, sum(e not in bridges for e in row) % 2))
        solved = solve_equations(equations, len(bridges))
        if solved is None:
            return None
        word, _ = solved
        return {e: word >> i & 1 for e, i in bridges.items()}

    def equality_minor(self):
        """Give a common pinning with exactly two complementary surviving words."""
        words = [0, 0]
        stack = [(0, None, (0, 1))]
        while stack:
            node, parent, incoming = stack.pop()
            kind, edges = self.parts[node]
            pos = edges.index(parent) if parent is not None else 0
            if kind == "C":
                first = [i % 2 for i in range(len(edges))]
                second = first.copy()
                center = pos if pos % 2 == 0 else pos-1
                for index in (center-1, center, center+1):
                    second[index] ^= 1
            elif kind == "E":
                first, second = [0, 0, 0], [1, 1, 1]
            else:
                first, second = [0, 0, 0], [0, 0, 0]
                first[pos], second[(pos+1) % 3] = 1, 1
            choices = (first, second) if parent is None else tuple(
                first if first[pos] == bit else second for bit in incoming)
            for i, e in enumerate(edges):
                if e == parent:
                    continue
                pair = tuple(w[i] for w in choices)
                if len(self.ends[e]) == 2:
                    other = sum(self.ends[e])-node
                    stack.append((other, e, pair))
                else:
                    for j, bit in enumerate(pair):
                        words[j] |= bit << (e-len(self.edges))
        pins = ((1 << self.arity)-1) ^ (words[0] ^ words[1])
        return pins, tuple(words)


def theta_graph(lengths):
    """The three paths share exactly their two tips and have the given edge lengths."""
    if len(lengths) != 3 or min(lengths) < 1 or lengths.count(1) > 1:
        raise ValueError("expected a simple three-path theta")
    graph, paths = nx.Graph(), []
    fresh = 2
    for length in lengths:
        path = [0]+list(range(fresh, fresh+length-1))+[1]
        graph.add_edges_from(zip(path, path[1:]))
        paths.append(path)
        fresh += length-1
    return graph, paths


def disk_theta_word(left, right):
    """Boundary word in W,E path order, given each visible set bit on the two outer paths."""
    b = 1-left[-1]-right[-1]
    if b < 0:
        return None
    word = []
    for path in (left, right):
        previous = b
        for x in path:
            word.extend((1-previous-x, x))
            previous = x
    return tuple(word) if min(word) >= 0 else None


def disk_theta_certificate(r, s):
    """Give two opposite-parity maximal words, or the two unsupported-exchange partners at r=s=1."""
    if min(r, s) < 1:
        raise ValueError("each outer path needs a clause and a set port")
    left, right = [0]*r, [0]*s
    if r == s == 1:
        return disk_theta_word([1], [0]), disk_theta_word([0], [1])
    long_path, opposite = (left, right) if r >= 2 else (right, left)
    opposite[-1] = 1
    first = disk_theta_word(left, right)
    long_path[0] = 1
    return first, disk_theta_word(left, right)
