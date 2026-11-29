"""Construct old words for received four-row cores with one outer literal per site."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product

import networkx as nx

from projected_clause_labels_on_the_compact_sat_source import ClauseLabelSource, complete_from_local_labels


def literal_loss(rows, word):
    return sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in rows)


@dataclass(frozen=True)
class Core:
    sites: tuple
    switch: int
    legal: tuple
    maximal: tuple
    slots: tuple
    exclusive: bool
    paid: bool

    @classmethod
    def from_masks(cls, sites, switch, allowed):
        legal = tuple(sorted(allowed))
        maximal = tuple(x for x in legal if not any(x != y and x & y == x for y in legal))
        live = 0
        for x in maximal:
            live |= x
        rank = max(map(int.bit_count, maximal))
        exclusive = len(maximal) == 2 and set(map(int.bit_count, maximal)) == {1, 2}
        if exclusive:
            slots = ()
        elif rank == 2 and len(maximal) == 2:
            common = maximal[0] & maximal[1]
            slots = (common, live ^ common)
        else:
            slots = (live,) * rank
        return cls(sites, switch, legal, maximal, slots, exclusive, rank == 1)

    def extend(self, requests):
        return next(x for x in self.maximal if requests & x == requests)


@dataclass(frozen=True)
class Result:
    word: dict
    loss: int
    distance: int
    sacrificed: int


class FourRowSource:
    def __init__(self, rows):
        self.labels = ClauseLabelSource(rows)
        self.rows = self.labels.rows
        grouped = defaultdict(list)
        for row in self.rows:
            grouped[tuple(sorted(map(abs, row)))].append(row)
        if any(len(rows) not in (1, 4, 5) for rows in grouped.values()):
            raise ValueError("expected four internal clauses and one exterior occurrence per site")
        self.outside = tuple(rows[0] for scope, rows in sorted(grouped.items()) if len(rows) == 1)
        self.isolated = {scope: self.labels.allowed[scope][0]
                         for scope, rows in grouped.items() if len(rows) == 5}
        self.incident = {}
        for i, row in enumerate(self.outside):
            for v in row:
                if abs(v) in self.incident:
                    raise ValueError("exterior clauses must partition the active sites")
                self.incident[abs(v)] = i, int(v < 0)
        self.cores = []
        for sites, clauses in sorted(grouped.items()):
            if len(clauses) != 4:
                continue
            switch = sum(self.incident[v][1] << j for j, v in enumerate(sites))
            self.cores.append(Core.from_masks(sites, switch,
                                              (x ^ switch for x in self.labels.allowed[sites])))
        if len(self.cores) != len(self.outside):
            raise ValueError("exterior clauses must partition the active sites")

    def result(self, masks):
        word = {}
        for sites, value in self.isolated.items():
            word.update((v, value >> j & 1) for j, v in enumerate(sites))
        for core, mask in zip(self.cores, masks, strict=True):
            value = mask ^ core.switch
            word.update((v, value >> j & 1) for j, v in enumerate(core.sites))
        labels = self.labels.nearest_labels(word)
        distance = sum(self.labels.weights[s] * sum((label >> j & 1) != word[v]
                                                    for j, v in enumerate(s))
                       for s, label in labels.items())
        return Result(word, literal_loss(self.rows, word), distance,
                      sum(x not in c.legal for c, x in zip(self.cores, masks, strict=True)))

    def hall_word(self):
        """Freeze rigid cores; match one legal outward port at each remaining core."""
        graph = nx.Graph()
        covered = set()
        rigid = {}
        for i, core in enumerate(self.cores):
            if len(core.maximal) == 1 and core.maximal[0].bit_count() == 2:
                mask = core.maximal[0]
                rigid[i] = mask
                covered.update(self.incident[v][0] for j, v in enumerate(core.sites)
                               if mask >> j & 1)
        for i, core in enumerate(self.cores):
            if i in rigid:
                continue
            for j, v in enumerate(core.sites):
                row, _ = self.incident[v]
                if row not in covered:
                    graph.add_edge(i, -1-row, bit=1 << j)
        left = {v for v in graph if v >= 0}
        match = nx.bipartite.maximum_matching(graph, top_nodes=left)
        masks = []
        for i, core in enumerate(self.cores):
            req = graph[i][match[i]]["bit"] if i in match else 0
            masks.append(rigid[i] if i in rigid else core.extend(req))
        result = self.result(masks)
        deficiency = len(self.outside) - len(covered) - len(match) // 2
        assert result.distance == result.loss <= deficiency <= len(rigid) // 3
        return result, deficiency, len(rigid)

    def compact_word(self, printed, addresses, *, old=None, fresh_true_literals=()):
        """Complete the public compiler's named exterior and return every microscopic bit."""
        if old is None:
            old = self.hall_word()[0].word
        labels = self.labels.nearest_labels(old)
        return complete_from_local_labels(printed, labels, addresses, fresh_true_literals=fresh_true_literals)

    def optimum(self, core_clean=False):
        """An unweighted matching per choice at the two-choice exclusive cores."""
        best = self.hall_word()[0]
        if best.loss == 0:
            return best
        exclusive = [i for i, core in enumerate(self.cores) if core.exclusive]
        paid = {i for i, core in enumerate(self.cores) if core.paid and not core_clean}
        for choice in product(*(self.cores[i].maximal for i in exclusive)):
            modes = dict(zip(exclusive, choice, strict=True))
            graph = nx.Graph()
            for i, core in enumerate(self.cores):
                if i in paid:
                    nodes = [("slot", i, j) for j in range(3)]
                    graph.add_edges_from(((nodes[0], nodes[1]), (nodes[1], nodes[2]),
                                          (nodes[2], nodes[0])))
                    slots = (1, 2, 4)
                elif i in modes:
                    slots = (modes[i],) * modes[i].bit_count()
                else:
                    slots = core.slots
                for a, ports in enumerate(slots):
                    for j, v in enumerate(core.sites):
                        if ports >> j & 1:
                            graph.add_edge(("row", self.incident[v][0]), ("slot", i, a), bit=1 << j)
            match = nx.max_weight_matching(graph, maxcardinality=True)
            requests = [0] * len(self.cores)
            for a, b in match:
                if b[0] == "row":
                    a, b = b, a
                if a[0] == "row":
                    requests[b[1]] |= graph[a][b]["bit"]
            masks = []
            for i, (core, req) in enumerate(zip(self.cores, requests, strict=True)):
                if i in modes:
                    masks.append(modes[i])
                elif i in paid and req.bit_count() >= 2:
                    masks.append(7)
                else:
                    masks.append(core.extend(req))
            result = self.result(masks)
            assert result.loss == len(self.outside) + len(paid) - len(match)
            if (result.loss, result.distance) < (best.loss, best.distance):
                best = result
            if best.loss == 0:
                break
        return best


def forbidden(sites, mask):
    return tuple(-v if mask >> j & 1 else v for j, v in enumerate(sites))


def split_source(rows):
    """Replace each of the five occurrences by a mode core, in a directed five-cycle.

    Triples of clone ports have roles (original literal, incoming consequent,
    outgoing antecedent). Each implication also receives one forced-false port.
    The returned lifter takes a separate bit for each original occurrence.
    """
    source = ClauseLabelSource(rows)
    groups = defaultdict(list)
    ports = []
    clauses = []
    for r, row in enumerate(source.rows):
        for j, v in enumerate(row):
            i = 3*r + j
            sites = (3*i+1, 3*i+2, 3*i+3)
            ports.append(sites)
            groups[abs(v)].append(i)
            pair = 5 if v < 0 else 3
            legal = {1, pair ^ 1, pair, 7 ^ pair}
            clauses.extend(forbidden(sites, x) for x in range(8) if x not in legal)
        clauses.append(tuple(ports[3*r+j][0] for j in range(3)))
    n = len(ports)
    rigid = [(3*(n+i)+1, 3*(n+i)+2, 3*(n+i)+3) for i in range(n)]
    for i, sites in enumerate(rigid):
        clauses.extend(forbidden(sites, x) for x in (1, 3, 5, 7))
    for group in groups.values():
        for i, j in zip(group, group[1:]+group[:1], strict=True):
            clauses.append((ports[i][2], ports[j][1], rigid[i][0]))
    for i in range(0, n, 3):
        clauses.append(tuple(rigid[(i+j) % n][1] for j in range(3)))
        clauses.append(tuple(rigid[(i+1+j) % n][2] for j in range(3)))

    def lift(clones):
        if len(clones) != n or any(x not in (0, 1) for x in clones):
            raise ValueError("supply one Boolean bit per indexed occurrence")
        word = {}
        for i, bit in enumerate(clones):
            v = source.rows[i//3][i%3]
            word.update(zip(ports[i], (bit ^ (v < 0), bit, 1-bit), strict=True))
            word.update(zip(rigid[i], (0, 1, 1), strict=True))
        return word

    return tuple(clauses), lift
