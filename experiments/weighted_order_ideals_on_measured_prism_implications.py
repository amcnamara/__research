"""Exact measured prism draws via signed implications and weighted order ideals."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, FillTable, ReceivedMatchingReference, port_tables, rational_index, remove_forced,
)


def transitively_orient(graph):
    """Greedy implication classes (Golumbic and Trenk, section 1.4.2), followed by verification."""
    adj = {u: set(graph[u]) for u in graph}
    out = nx.DiGraph()
    out.add_nodes_from(graph)
    for i, j in graph.edges:
        if j not in adj[i]:
            continue
        work = [(i, j)]
        forced = set()
        while work:
            u, v = work.pop()
            if (u, v) in forced:
                continue
            if (v, u) in forced:
                raise ValueError("incomparable pairs have no transitive orientation")
            forced.add((u, v))
            work.extend((u, x) for x in adj[u]-adj[v] if x != v)
            work.extend((y, v) for y in adj[v]-adj[u] if y != u)
        for u, v in sorted(forced):
            out.add_edge(u, v)
            adj[u].remove(v)
            adj[v].remove(u)
    if not nx.is_directed_acyclic_graph(out) or any(
            not out.has_edge(i, k) for j in out for i in out.pred[j] for k in out.succ[j]):
        raise ValueError("incomparable pairs failed the transitive orientation test")
    return out


class WeightedIdeals:
    """Chain recurrence with the weight of all newly covered sites on each step."""
    def __init__(self, poset, weights):
        self.order = nx.transitive_closure_dag(poset)
        self.down = {x: frozenset({x} | set(self.order.pred[x])) for x in self.order}
        conflict = nx.complement(self.order.to_undirected())
        other = self.other = transitively_orient(conflict)
        self.last = {None: F(1)}
        self.steps = {}
        for v in nx.topological_sort(other):
            step = self.steps[v] = {}
            for u in (None, *other.pred[v]):
                fresh = self.down[v] if u is None else self.down[v]-self.down[u]
                step[u] = self.last[u]*prod(weights[x] for x in fresh)
            self.last[v] = sum(step.values())
        self.total = sum(self.last.values())

    def draw(self, rng):
        v = tuple(self.last)[rational_index(self.last.values(), rng)]
        selected = set()
        while v is not None:
            selected.update(self.down[v])
            step = self.steps[v]
            v = tuple(step)[rational_index(step.values(), rng)]
        return selected


def remove_implied(roots, tables):
    """Use the entire binary support to fix every globally forced bit before testing gauges."""
    reach = nx.DiGraph()
    reach.add_nodes_from(product(roots, (0, 1)))
    for table in tables:
        if len(table.roots) > 2:
            raise ValueError("expected binary services after local propagation")
        if len(table.roots) == 2:
            u, v = table.roots
            for a, b in set(product((0, 1), repeat=2))-table.words.keys():
                reach.add_edge((u, a), (v, 1-b))
                reach.add_edge((v, b), (u, 1-a))
    forced = {}
    for r in roots:
        for a in (0, 1):
            if nx.has_path(reach, (r, a), (r, 1-a)):
                if r in forced:
                    raise EmptyShore("a Boolean site cannot take either value")
                forced[r] = 1-a
    filtered = []
    for table in tables:
        keep = [i for i, v in enumerate(table.roots) if v not in forced]
        words = {tuple(k[i] for i in keep): w for k, w in table.words.items()
                 if all(forced.get(v, d) == d for v, d in zip(table.roots, k, strict=True))}
        if not words:
            raise EmptyShore("no supported filling after implied pins")
        filtered.append(FillTable(tuple(table.roots[i] for i in keep), words))
    return forced, filtered


def oriented(roots, tables):
    links = defaultdict(list)
    unary = {v: [1, 1] for v in roots}
    scalar = 1
    forbidden = []
    for table in tables:
        row = table.words
        if len(table.roots) == 0:
            scalar *= len(row[()])
        elif len(table.roots) == 1:
            u, = table.roots
            for a in (0, 1):
                unary[u][a] *= len(row[(a,)])
        else:
            u, v = table.roots
            for a, b in set(product((0, 1), repeat=2))-row.keys():
                links[u].append((v, a ^ b ^ 1))
                links[v].append((u, a ^ b ^ 1))
                forbidden.append((u, v, a, b))
            if len(row) == 2:
                for (a, _), words in row.items():
                    unary[u][a] *= len(words)
    flip = {}
    for u in sorted(roots):
        if u in flip:
            continue
        flip[u] = 0
        stack = [u]
        while stack:
            r = stack.pop()
            for v, delta in links[r]:
                bit = flip[r] ^ delta
                if v not in flip:
                    flip[v] = bit
                    stack.append(v)
                elif flip[v] != bit:
                    raise ValueError("no consistent implication gauge")
    # Arcs point from a lower position to a higher one. Taking the latter forces the former.
    dag = nx.DiGraph()
    dag.add_nodes_from(sorted(roots))
    for u, v, a, b in forbidden:
        assert (a ^ flip[u]) != (b ^ flip[v])
        dag.add_edge(*((v, u) if a ^ flip[u] else (u, v)))
    poset = nx.condensation(dag)
    where = poset.graph["mapping"]
    weights = {v: F(1) for v in poset}
    for v in roots:
        scalar *= unary[v][flip[v]]
        weights[where[v]] *= F(unary[v][1-flip[v]], unary[v][flip[v]])
    return scalar, flip, poset, where, weights


class IdealShore:
    def __init__(self, law, old, logical):
        self.old, self.n = old, law.n
        size, raw = port_tables(law, old, logical)
        self.local, tables = remove_forced(raw)
        roots = set(range(size))-self.local.keys()
        self.pins, self.tables = remove_implied(roots, tables)
        data = oriented(roots-self.pins.keys(), self.tables)
        self.constant, self.flip, self.poset, self.where, self.weights = data
        self.ideals = WeightedIdeals(self.poset, self.weights)
        self.count = self.constant*self.ideals.total
        assert self.count.denominator == 1

    def mass(self, count=None):
        return self.count

    def draw(self, count, rng):
        chosen = self.ideals.draw(rng)
        values = {v: int(i in chosen) ^ self.flip[v] for v, i in self.where.items()}
        word = self.old
        for j, table in enumerate(self.tables):
            key = tuple(values[v] for v in table.roots)
            word |= rng.choice(table.words[key]) << (self.n+12*j)
        return word


class ReceivedIdealReference(ReceivedMatchingReference):
    shore_type = IdealShore

    def logical_draw(self, rng):
        return self.choose_logical(rng, None)


def draw_numbered_ideal(printed, pins, observations, rng, **options):
    reader = NumberedCyclicSAT(printed)
    model = ReceivedIdealReference(reader, pins, observations, **options)
    return reader.native.complete(model.draw(rng))
