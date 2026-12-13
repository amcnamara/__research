"""Proper ternary signings with two inconsistent charge choices.

The unconditioned formula has a unique genuine solution. When the marker is
pinned to the other value, each charge supplies local integral counts. The
counts have total 8 or 27 before combination. Variable and clause positions
in the final segment are part of the public encoder.
"""

from itertools import combinations, product

from normalized_cubic_slices_on_a_signed_three_sat_input import (
    EDGES, Program, direction, holds,
)


def ports(i):
    return [e for e in EDGES if i in e]


class Sectors(Program):
    def __init__(self, forced, half=18, segments=1, swap=True):
        self.forced = forced
        self.rows, self.where = [], []
        self.owner = [None]+[0]*7
        self.toggle = {2: 6, 3: 7}
        b, y, f = 1, 2, 3
        for v in product(range(2), repeat=3):
            if any(v):
                self.put(0, tuple(-(i+3) if bit else i+3 for i, bit in enumerate(v)))
        self.put(0, (b, y if forced else -y, f))
        self.put(0, (-b, 6, 7))
        for switch in self.toggle.values():
            self.put(0, (b, -switch, f))
        self.put(0, (-6, -7, f))

        self.real, self.shift = {}, {}
        for q, switch in self.toggle.items():
            def symbol(i):
                group = tuple(self.new(i) for _ in range(q))
                self.put(i, group if q == 3 else group+(f,))
                for a, d in combinations(group, 2):
                    self.put(i, (-a, -d, f))
                return group

            self.real[q] = {edge: symbol(edge[0]) for edge in EDGES}
            self.shift[q] = symbol(0)
            for e, group in self.real[q].items():
                self.put(e[0], (switch, group[0], f))
            for j, var in enumerate(self.real[q][0, 1]):
                self.put(0, (switch, -var, self.shift[q][j]))
                self.put(0, (-switch, -var, self.shift[q][(j-1) % q]))
            for i in range(4):
                edges = ports(i)
                words = [self.shift[q] if (i, e) == (0, (0, 1))
                         else self.real[q][e] for e in edges]
                for values in product(range(q), repeat=3):
                    if sum(direction(i, e)*v for e, v in zip(edges, values)) % q:
                        self.put(i, tuple(-g[v] for g, v in zip(words, values)))

        if (self.n+len(self.rows)) % 2 == 0:
            self.put(0, self.rows[0])
        self.half = half
        self.segments = []
        for _ in range(segments):
            free = [self.new(0) for _ in range(4*half)]
            flips = []
            for i, z in enumerate(free):
                k = i ^ int(swap and i >= 2*half)
                flips.append((z, len(self.rows)+k-i))
                self.put(0, (b, f, -free[k]))
            self.segments.append(flips)
        self.free = {z for segment in self.segments for z, _ in segment}
        assert (self.n+len(self.rows)) % 2 == 1

    def record(self, vertex, chosen, colors, tag):
        data = {1: int(bool(chosen)), 2: tag, 3: 0, 4: 0, 5: 0,
                6: int(chosen == 2), 7: int(chosen == 3)}
        for q in self.toggle:
            for e in ports(vertex):
                v = colors[e] if chosen == q else 0
                for j, z in enumerate(self.real[q][e]):
                    data[z] = int(j == v)
            if vertex == 0:
                v = (colors[0, 1]-1) % q if chosen == q else 0
                data.update({z: int(j == v) for j, z in enumerate(self.shift[q])})
        if vertex == 0:
            data.update(dict.fromkeys(self.free, 0))
        return data

    def local_choices(self, q, tag):
        tables = []
        for i in range(4):
            edges = ports(i)
            records = []
            for values in product(range(q), repeat=3):
                if sum(direction(i, e)*v for e, v in zip(edges, values)) % q == int(i == 0):
                    records.append(self.record(i, q, dict(zip(edges, values)), tag))
            assert len(records) == q*q
            tables.append(records)
        return tables

    def total(self, chosen, colors, tag):
        table = dict(zip(EDGES, colors, strict=True))
        result = {}
        for i in range(4):
            vals = self.record(i, chosen, table, tag)
            assert all(result[j] == vals[j] for j in vals.keys() & result.keys())
            result.update(vals)
        assert len(result) == self.n
        return result

    def is_word(self, values):
        return all(holds(c, values) for c in self.rows)
