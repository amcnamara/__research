"""A proper 3-CNF with one genuine sector and inconsistent ternary charges.

Mark variable 2. Variable 1 activates the charge. The inactive choice forces
the marked bit, even if the appended formula has several solutions. Two
different normalized cubic tensors always exist in the active sector.
"""

from functools import cache
from itertools import combinations, product

from check_protected_offsets_by_full_binary_prism_tensors import gate_space
from reading_a_forced_bit_in_the_phase_of_an_affine_sat_file import linear_basis

EDGES = tuple(combinations(range(4), 2))


def direction(vertex, edge):
    return 1 if vertex == edge[0] else -1


def holds(row, values):
    return any(values[abs(lit)] == int(lit > 0) for lit in row)


class Program:
    mode = 1
    marker = 2
    zero = 3

    def __init__(self, forced, size=0, formula=()):
        self.forced = forced
        self.size, self.formula = size, tuple(formula)
        self.owner = [None]+[0]*5
        self.rows = []
        self.where = []
        b, y, f = self.mode, self.marker, self.zero
        self.inputs = [self.new(0) for _ in range(size)]
        for mask in range(1, 8):
            self.put(0, [(-1 if mask & (1 << j) else 1)*(3+j) for j in range(3)])
        self.put(0, (b, y if forced else -y, f))

        def symbol(i):
            w = tuple(self.new(i) for _ in range(3))
            self.put(i, w)
            for a, c in combinations(w, 2):
                self.put(i, (-a, -c, f))
            return w

        self.real = {e: symbol(e[0]) for e in EDGES}
        self.shift = symbol(0)
        for e, sym in self.real.items():
            self.put(e[0], (b, sym[0], f))
        for j, var in enumerate(self.real[0, 1]):
            self.put(0, (b, -var, self.shift[j]))
            self.put(0, (-b, -var, self.shift[(j-1) % 3]))
        for i in range(4):
            ports = [e for e in EDGES if i in e]
            for values in product(range(3), repeat=3):
                if sum(direction(i, e)*z for e, z in zip(ports, values)) % 3:
                    def name(edge):
                        return self.shift if i == 0 and edge == (0, 1) else self.real[edge]
                    self.put(i, [-name(e)[z] for e, z in zip(ports, values)])
        self.gates = []
        for clause in formula:
            assert len({abs(x) for x in clause}) == len(clause) == 3
            a, c, d = [self.inputs[abs(lit)-1]*(1 if lit > 0 else -1) for lit in clause]
            h = self.new(0)
            self.gates.append((a, h))
            self.put(0, (-b, h, f))
            self.put(0, (-a, h, f))
            self.put(0, (b, a, -h))
            self.put(0, (h, c, d))
        if (self.n+len(self.rows)) % 2 == 0:
            self.put(0, self.rows[0])

    @property
    def n(self):
        return len(self.owner)-1

    def new(self, site):
        self.owner.append(site)
        return self.n

    def put(self, site, row):
        assert len({abs(j) for j in row}) == len(row) == 3
        self.rows.append(tuple(row))
        self.where.append(site)

    def local(self, i, values, tag, active=1, original=None):
        """Values of all wires read at vertex i, including adjacent shared symbols."""
        z = {1: active, 2: tag, 3: 0, 4: 0, 5: 0}
        for e, var in self.real.items():
            if i in e:
                for j, v in enumerate(var):
                    z[v] = int(values[e] == j)
        if i == 0:
            for j, v in enumerate(self.shift):
                z[v] = int((values[0, 1]-active) % 3 == j)
            z.update(zip(self.inputs, original or [0]*self.size))
            for a, h in self.gates:
                z[h] = int(active or z[abs(a)] == int(a > 0))
        return z

    def genuine(self, original):
        z = {}
        for i in range(4):
            w = self.local(i, dict.fromkeys(EDGES, 0), self.forced, 0, original)
            assert all(z[j] == w[j] for j in z.keys() & w.keys())
            z.update(w)
        assert len(z) == self.n
        return z

    def labels(self):
        names = [{j: v} for j in range(1, self.n+1) for v in range(2)]
        for row in self.rows:
            scope = sorted(map(abs, row))
            for values in product(range(2), repeat=3):
                record = dict(zip(scope, values))
                if holds(row, record):
                    names.append(record)
        return names


class Pseudo:
    """Local ternary flows give binary moments before the field encoder."""

    def __init__(self, p, tag):
        self.p = p
        self.states = []
        for i in range(4):
            ports = [e for e in EDGES if i in e]
            possible = []
            for values in product(range(3), repeat=3):
                if sum(direction(i, e)*z for e, z in zip(ports, values)) % 3 == int(i == 0):
                    possible.append(p.local(i, dict(zip(ports, values)), tag))
            assert len(possible) == 9
            self.states.append(possible)

        @cache
        def members(i, j):
            a, r = divmod(i, 9)
            c, s = divmod(j, 9)
            if a == c:
                return r == s
            left, right = self.states[a][r], self.states[c][s]
            return all(left[v] == right[v] for v in left.keys() & right.keys())

        self.adj = [sum(1 << j for j in range(36) if members(i, j)) for i in range(36)]
        self.groups, self.conflict = gate_space(p.rows)
        assert len(self.groups) == p.n+len(p.rows)
        self.names = p.labels()
        self.g = [p.owner[i] for i in range(1, p.n+1)]+p.where
        self.masks = [0]*len(self.names)
        self.hit = [0]*36
        for group, i in zip(self.groups, self.g):
            for r, values in enumerate(self.states[i]):
                selected = [k for k in group if all(values[v] == bit for v, bit in self.names[k].items())]
                assert len(selected) == 1
                a = selected[0]
                self.masks[a] |= 1 << (9*i+r)
                self.hit[9*i+r] |= 1 << a
        self.by_block = [sum(1 << j for j in g) for g in self.groups]

    def pair_prefix(self, a, b):
        """Total parity and the complete third-mode row at two predicate masks."""
        tail = level = 0
        for i in bits(a):
            for j in bits(b & self.adj[i]):
                level ^= 1
                tail ^= self.extensions(self.adj[i] & self.adj[j])
        return level, tail

    @cache
    def extensions(self, shared):
        z = 0
        for j in bits(shared):
            z ^= self.hit[j]
        return z

    @cache
    def fiber(self, a, b):
        return self.pair_prefix(a, b)

    def diagonal(self):
        return sum(((self.fiber(a, a)[1] >> j) & 1) << j for j, a in enumerate(self.masks))

    def contraction_ones(self):
        n = len(self.names)
        return [sum(self.fiber(self.masks[i], self.masks[j])[0] << j
                    for j in range(n)) for i in range(n)]

    def stats(self):
        from collections import Counter
        masks = Counter(self.masks)
        tests = live = entries = 0
        for a, count in masks.items():
            for b, mult in masks.items():
                level, tail = self.fiber(a, b)
                assert self.fiber(b, a) == (level, tail)
                assert all((g & tail).bit_count() % 2 == level for g in self.by_block)
                assert (tail.bit_count() & 1) == level
                tests += count*mult
                live += count*mult*int(bool(tail))
                entries += count*mult*tail.bit_count()
        # Any two conflicting labels correspond to incompatible local records.
        for i, j in combinations(range(len(self.names)), 2):
            if self.conflict(i, j):
                assert all(not self.adj[k] & self.masks[j] for k in bits(self.masks[i]))
        diag = self.diagonal()
        assert all((block & diag).bit_count() % 2 == 1 for block in self.by_block)
        rows = self.contraction_ones()
        assert all(((r >> i) & 1) == (diag >> i) & 1 for i, r in enumerate(rows))
        assert all((r.bit_count() & 1) == ((diag >> i) & 1) for i, r in enumerate(rows))
        return len(masks), tests, live, entries, len(linear_basis(rows))


def bits(s):
    while s:
        v = s & -s
        yield v.bit_length()-1
        s ^= v
