"""Exact signed clause-stabilizer pair orbits and two end-to-end NAE controls.

Pass --instance FILE for JSON containing rows, current, and optionally pins.
Signed integers name literals. Each pin is an opposed pair of signed literals.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from pathlib import Path
from random import Random


def normalized(row):
    return min(tuple(sorted(row)), tuple(sorted(-x for x in row)))


def transformed(row, mapping):
    return tuple((1 if x > 0 else -1)*mapping.get(abs(x), abs(x)) for x in row)


def signed_graph(rows, pins, current, omitted):
    graph, colors = [], []

    def vertex(color):
        graph.append(set())
        colors.append(color)
        return len(graph)-1

    def join(a, b):
        graph[a].add(b)
        graph[b].add(a)

    ports = {}
    for var in sorted({abs(x) for row in rows+pins for x in row}):
        center = vertex(("marked-variable" if var == omitted else "variable"))
        for sign in (1, -1):
            ports[sign*var] = vertex("literal")
            join(center, ports[sign*var])
    for i, row in enumerate(rows+pins):
        kind = "pin" if i >= len(rows) else "current" if i == current else "row"
        center = vertex(kind)
        for sign in (1, -1):
            orientation = vertex(kind+"-orientation")
            join(center, orientation)
            for lit in row:
                join(orientation, ports[sign*lit])
    return graph, colors


def isomorphic(graph, left, right):
    """Complete individualization/refinement reference for colored copies."""
    stack = [(left, right)]
    while stack:
        a, b = stack.pop()
        while True:
            types = {}

            def signatures(values):
                refined = []
                for i, value in enumerate(values):
                    key = (value, tuple(sorted(values[j] for j in graph[i])))
                    refined.append(types.setdefault(key, len(types)))
                return refined

            x, y = signatures(a), signatures(b)
            compatible = Counter(x) == Counter(y)
            if not compatible or len(set(x)) == len(set(a)):
                break
            a, b = x, y
        if not compatible:
            continue
        classes = defaultdict(list)
        for j, color in enumerate(x):
            classes[color].append(j)
        tied = [c for c in classes if len(classes[c]) > 1]
        if not tied:
            images = {color: j for j, color in enumerate(y)}
            image = [images[c] for c in x]
            if all({image[j] for j in nbrs} == graph[image[i]] for i, nbrs in enumerate(graph)):
                return True
            continue
        c = min(tied, key=lambda h: (len(classes[h]), h))
        source = classes[c][0]
        mark = len(classes)
        for target in reversed(range(len(y))):
            if y[target] == c:
                a1, b1 = x.copy(), y.copy()
                a1[source] = b1[target] = mark
                stack.append((a1, b1))
    return False


class Residual:
    def __init__(self, rows, pins, current):
        self.rows, self.pins, self.current = rows, pins, current
        self.row = rows[current]
        self.sites = sorted(abs(x) for x in self.row)
        self.records = rows+pins
        self.touch = defaultdict(set)
        for i, row in enumerate(self.records):
            for x in row:
                self.touch[abs(x)].add(i)

    def check_map(self, mapping):
        if normalized(transformed(self.row, mapping)) != normalized(self.row):
            return False
        touched = set().union(*(self.touch[v] for v in mapping))
        before, after = Counter(), Counter()
        for i in touched:
            kind = i >= len(self.rows)
            row = self.records[i]
            before[kind, normalized(row)] += 1
            after[kind, normalized(transformed(row, mapping))] += 1
        return before == after

    def can_exchange(self, first, second):
        def degree(site):
            records = self.touch[site]
            return len(records), sum(i < len(self.rows) for i in records)
        if degree(first) != degree(second):
            return False
        local = set()
        for i in self.touch[first] | self.touch[second]:
            local.update(abs(lit) for lit in self.records[i])
        local -= set(self.sites)
        # Look for an explicit involution moving the two omitted sites and,
        # optionally, one pair of their neighbors. Verify its full signed image.
        swaps = [(first, second)]
        for extra in [None, *combinations(sorted(local), 2)]:
            pairs = swaps if extra is None else swaps+[extra]
            for signs in product((1, -1), repeat=len(pairs)):
                mapping = {}
                for (a, b), sign in zip(pairs, signs):
                    mapping[a], mapping[b] = sign*b, sign*a
                if self.check_map(mapping):
                    return True
        graph, left = signed_graph(self.rows, self.pins, self.current, first)
        _, right = signed_graph(self.rows, self.pins, self.current, second)
        return isomorphic(graph, left, right)

    def orbits(self):
        unseen = set(self.sites)
        output = []
        while unseen:
            v = min(unseen)
            part = [v]+[w for w in sorted(unseen-{v}) if self.can_exchange(v, w)]
            unseen.difference_update(part)
            output.append(part)
        return output


class Parities:
    def __init__(self, sites):
        self.parent = {s: s for s in sites}
        self.offset = {s: 0 for s in sites}
        self.size = {s: 1 for s in sites}

    def root(self, v):
        if self.parent[v] != v:
            p, bit = self.root(self.parent[v])
            self.offset[v] ^= bit
            self.parent[v] = p
        return self.parent[v], self.offset[v]

    def relation(self, a, b):
        p, x = self.root(abs(a))
        q, y = self.root(abs(b))
        return x ^ y ^ (a < 0) ^ (b < 0) if p == q else None

    def oppose(self, a, b):
        p, x = self.root(abs(a))
        q, y = self.root(abs(b))
        shift = x ^ y ^ (a < 0) ^ (b < 0) ^ 1
        if p == q:
            return shift == 0
        if self.size[p] < self.size[q]:
            p, q = q, p
        self.parent[q], self.offset[q] = p, shift
        self.size[p] += self.size[q]
        return True


def select_pair(rows, pins, current, dsu, rng):
    row = rows[current]
    pairs = list(combinations(row, 2))
    for pair in pairs:
        if dsu.relation(*pair) == 1:
            return pair, "parity"
    eligible = [pair for pair in pairs if dsu.relation(*pair) != 0]
    if len(eligible) < 3:
        return (eligible[0] if eligible else None), "parity"
    residual = Residual(rows, pins, current)
    # One mapped pair is already a complete positive certificate.
    for a, b in combinations(residual.sites, 2):
        if residual.can_exchange(a, b):
            return tuple(x for x in row if abs(x) != a), "orbit"
    return rng.choice(eligible), "guess"


def torus(size):
    assert size >= 4 and size % 2 == 0
    edges = []
    for i, j in product(range(size), repeat=2):
        a = 1+i*size+j
        for b in (1+((i+1) % size)*size+j, 1+i*size+(j+1) % size):
            edges.append((a, b))
    return edges


def symmetric_source(size, seed):
    edges = torus(size)
    sites = size**2
    cores, companions = [], []
    for a, b in edges:
        u, v = sites+1, sites+2
        sites += 2
        cores.append((a, u, v))
        companions.extend(((a, b, -v), (a, b, -u)))
    rng = Random(seed)
    signs = {s: rng.choice((1, -1)) for s in range(1, sites+1)}
    return [tuple(x*signs[abs(x)] for x in row) for row in cores+companions], len(edges)


def positive(size, seed):
    rng = Random(seed+35)
    rows, edges = symmetric_source(size, seed)
    sites = {abs(x) for row in rows for x in row}
    dsu, pins = Parities(sites), []
    counts = Counter()
    for current in range(len(rows)):
        pair, why = select_pair(rows, pins, current, dsu, rng)
        assert pair and dsu.oppose(*pair)
        pins.append(pair)
        counts[why] += 1
    word = {s: dsu.root(s)[1] for s in sites}
    assert all(len({word[abs(x)] ^ (x < 0) for x in row}) > 1 for row in rows)
    assert counts["orbit"] == edges and counts["guess"] == 0
    return len(rows), counts


def brute_orbits(rows, pins, current):
    sites = sorted({abs(x) for row in rows+pins for x in row})
    residual = Residual(rows, pins, current)
    images = {v: set() for v in residual.sites}
    for perm in permutations(sites):
        for signs in product((1, -1), repeat=len(sites)):
            mapping = {v: w*s for v, w, s in zip(sites, perm, signs)}
            if residual.check_map(mapping):
                for v in images:
                    images[v].add(abs(mapping[v]))
    return sorted({tuple(sorted(part)) for part in images.values()})


def graph_controls():
    rows = [(1, 2, -3), (-1, 2, 4), (1, -2, -4)]
    checked = 0
    for count in (1, 2, 3):
        selected = rows[:count]
        for pins in ([], [(1, 2)], [(1, -3)]):
            for i, row in enumerate(selected):
                expected = brute_orbits(selected, pins, i)
                assert sorted(map(tuple, Residual(selected, pins, i).orbits())) == expected
                for a, b in combinations(sorted(map(abs, row)), 2):
                    graph, left = signed_graph(selected, pins, i, a)
                    _, right = signed_graph(selected, pins, i, b)
                    assert isomorphic(graph, left, right) == any(a in p and b in p for p in expected)
                    checked += 1
    return checked


def negative():
    triples = [(0,1,2),(0,3,6),(0,4,8),(0,5,7),(1,3,8),(4,1,7),
               (6,1,5),(3,2,7),(2,4,6),(8,2,5),(5,3,4),(7,6,8)]
    rows = [(-(a+1), b+1, c+1) for a, b, c in triples]
    tagged = rows+[(2, 10, 11), (3, 12, 13), (3, 14, 15)]
    assert Residual(tagged, [], 0).orbits() == [[1], [2], [3]]
    first_rounds = 0
    for k in (1, 2, 3, 4):
        core_rows, others, viable_pairs = [], [], []
        last = 0
        previous = None
        rng = Random(29+k)
        for i in range(k):
            ids = {}
            for site in range(1, 16):
                if i and site == 8:
                    ids[site] = previous
                else:
                    last += 1
                    ids[site] = last * rng.choice((1, -1))
            previous = ids[9]
            moved = [tuple((1 if x > 0 else -1)*ids[abs(x)] for x in row) for row in tagged]
            local = {abs(ids[v]): v-1 for v in range(1, 10)}

            def value(lit, word):
                return ((word >> local[abs(lit)]) & 1) ^ (lit < 0)

            witnesses = [word for word in range(512)
                         if all(len({value(x, word) for x in row}) > 1 for row in moved[:12])]
            assert len(witnesses) == 2
            viable_pairs.append([any(value(a, w) != value(b, w) for w in witnesses)
                                 for a, b in combinations(moved[0], 2)])
            core_rows.append(moved[0])
            others.extend(moved[1:])
        chain = core_rows+others
        dsu = Parities(range(1, last+1))
        pins = []
        for j in range(k):
            pair, why = select_pair(chain, pins, j, dsu, rng)
            assert why == "guess" and all(dsu.relation(*p) is None for p in combinations(chain[j], 2))
            assert dsu.oppose(*pair)
            pins.append(pair)
        survives = 0
        for decisions in product(range(3), repeat=k):
            # All possible first-round oppositions. In logical coordinates
            # the two sites after the single negative site cannot be opposed.
            survives += all(choices[j] for choices, j in zip(viable_pairs, decisions))
            first_rounds += 1
        assert F(survives, 3**k) == F(2,3)**k
    moment = F(0)
    witness = []
    for word in range(1 << 9):
        loss = sum(len({((word >> (abs(x)-1)) & 1) ^ (x < 0) for x in row}) == 1 for row in rows)
        moment += F(1, 2**(9+loss))
        if not loss:
            witness.append(word)
    assert witness == [0, 511] and moment == F(23873, 131072)
    assert 2**15 * (moment*F(7,8)**3)**8 < F(1,2)**8
    return moment, first_rounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance", type=Path)
    args = parser.parse_args()
    if args.instance:
        instance = json.loads(args.instance.read_text())
        rows = [tuple(r) for r in instance["rows"]]
        pins = [tuple(p) for p in instance.get("pins", [])]
        current = instance["current"]
        if not 0 <= current < len(rows):
            raise ValueError("current must index a source row")
        for arity, records in ((3, rows), (2, pins)):
            if any(len(row) != arity or any(not isinstance(x, int) or x == 0 for x in row)
                   or len(set(map(abs, row))) != arity for row in records):
                raise ValueError("Each record requires distinct sites and the indicated arity")
        groups = Residual(rows, pins, current).orbits()
        print(json.dumps([[list(x for x in rows[current] if abs(x) != v) for v in group]
                          for group in groups]))
        return
    print("Colored graph comparisons against all signed permutations:", graph_controls())
    for size in (4, 6):
        for seed in (17, 41):
            count, result = positive(size, seed)
            print("Switched torus", size, "rows", count, "choices", dict(result))
    moment, rounds = negative()
    print("Tagged core loss moment:", moment, "first-round choices:", rounds)


if __name__ == "__main__":
    main()
