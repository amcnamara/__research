"""Construct a factored polynomial-calculus refutation on 168 numbered private clauses."""

from functools import cache
from itertools import product
from math import prod


class ProofCircuit:
    """Store the multiplier variables and the three permitted types of relation leaves."""

    def __init__(self):
        self.nodes = []
        self.zero = self.node(("integer", 0))
        self.one = self.node(("integer", 1))

    @cache
    def node(self, instruction):
        name = len(self.nodes)
        self.nodes.append(instruction)
        return name

    def add(self, *args):
        args = tuple(i for i in args if i != self.zero)
        if not args:
            return self.zero
        return args[0] if len(args) == 1 else self.node(("add", *args))

    def multiply(self, *args):
        if self.zero in args:
            return self.zero
        args = tuple(i for i in args if i != self.one)
        if not args:
            return self.one
        return args[0] if len(args) == 1 else self.node(("multiply", *args))

    def minus(self, x):
        return self.multiply(self.node(("integer", -1)), x)


def legal_atoms(row):
    return tuple(a for a in range(8)
                 if any((a >> i & 1) == (v > 0) for i, v in enumerate(row)))


class SquareRefutation:
    def __init__(self, raw, rows, groups, block):
        self.raw, self.rows = raw, rows
        self.sites = tuple(range(9*block+1, 9*block+10))
        self.primary = tuple(range(24*block, 24*(block+1)))
        self.cycles = {}
        for site in self.sites:
            cycle = tuple(groups[site])
            assert len(cycle) == 8
            self.cycles.update((u, cycle) for u in cycle)
        self.roots = tuple(groups[v][0] for v in self.sites)
        self.c = ProofCircuit()

    @cache
    def labels(self, r, requirements=()):
        wanted = dict(requirements)
        return tuple(a for a in legal_atoms(self.rows[r])
                     if all((a >> j & 1) == wanted[abs(v)] for j, v in enumerate(self.rows[r])
                            if abs(v) in wanted))

    def bit(self, r, v, b):
        assert any(abs(lit) == v for lit in self.rows[r])
        return self.c.add(*(self.c.node(("variable", r, a)) for a in self.labels(r, ((v, b),))))

    def primary_bit(self, u, b):
        return self.bit((u-1)//3, u, b)

    @cache
    def same_name(self, r, s, v, b):
        c = self.c
        if r == s:
            return c.zero
        left, right = set(self.labels(r, ((v, b),))), set(self.labels(s, ((v, b),)))
        terms = [c.multiply(self.bit(r, v, b), c.node(("partition", s))),
                 c.minus(c.multiply(self.bit(s, v, b), c.node(("partition", r))))]
        for a, d in product(self.labels(r), self.labels(s)):
            if (a in left) != (d in right):
                conflict = c.node(("conflict", r, a, s, d))
                terms.append(conflict if a in left else c.minus(conflict))
        return c.add(*terms)

    @cache
    def collapse(self, r, requirements):
        """Prove product of bit indicators minus their common row-outcome sum."""
        c = self.c
        if len(requirements) <= 1:
            return c.zero
        prefix, last = requirements[:-1], requirements[-1]
        terms = [c.multiply(self.collapse(r, prefix), self.bit(r, *last))]
        terms.extend(c.node(("row_product", r, a, b))
                     for a in self.labels(r, prefix) for b in self.labels(r, (last,)))
        return c.add(*terms)

    @cache
    def implies(self, u, v):
        """Refute a one at u followed by a zero at v along their directed clone cycle."""
        c = self.c
        cycle = self.cycles[u]
        pos = cycle.index(u)
        length = (cycle.index(v) - pos) % len(cycle)
        assert length
        if length > 1:
            mid = cycle[(pos + length//2) % len(cycle)]
            return c.add(c.multiply(self.implies(u, mid), self.primary_bit(v, 0)),
                         c.multiply(self.primary_bit(u, 1), self.implies(mid, v)),
                         c.multiply(self.primary_bit(u, 1), self.primary_bit(v, 0),
                                    c.node(("partition", (mid-1)//3))))
        g = len(self.raw) + 2 * (u-1)
        h = g + 1
        requirements = ((u, 1), (v, 0))
        bad, = self.labels(g, requirements)
        excluded = c.add(c.multiply(c.node(("variable", g, bad)), c.node(("partition", h))),
                         *(c.node(("conflict", g, bad, h, a)) for a in self.labels(h)))
        return c.add(c.multiply(self.same_name((u-1)//3, g, u, 1), self.primary_bit(v, 0)),
                     c.multiply(self.bit(g, u, 1), self.same_name((v-1)//3, g, v, 0)),
                     self.collapse(g, requirements), excluded)

    @cache
    def copy_difference(self, u, v, b):
        c = self.c
        if u == v:
            return c.zero
        forward, backward = self.implies(u, v), self.implies(v, u)
        return c.add(c.multiply(self.primary_bit(u, b), c.node(("partition", (v-1)//3))),
                     c.minus(c.multiply(self.primary_bit(v, b), c.node(("partition", (u-1)//3)))),
                     forward if b else backward, c.minus(backward if b else forward))

    def word_contradiction(self, bits):
        c = self.c
        values = dict(zip(self.sites, bits))
        row = next(r for r in self.primary if all(values[abs(v)] != (v > 0) for v in self.raw[r]))
        copies = [abs(v) for v in self.rows[row]]
        factors = [self.primary_bit(u, b) for u, b in zip(self.roots, bits)]
        terms = []
        ports = [self.sites.index(abs(v)) for v in self.raw[row]]
        for u, i in zip(copies, ports):
            others = factors[:i] + factors[i+1:]
            terms.append(c.multiply(*others, self.copy_difference(self.roots[i], u, bits[i])))
            factors[i] = self.primary_bit(u, bits[i])
        requirements = tuple((u, bits[i]) for i, u in zip(ports, copies))
        assert not self.labels(row, requirements)
        terms.append(c.multiply(*(a for i, a in enumerate(factors) if i not in ports),
                                self.collapse(row, requirements)))
        return c.add(*terms)

    def build(self):
        c = self.c
        terms = [self.word_contradiction(bits) for bits in product((0, 1), repeat=9)]
        prefix = c.one
        for u in self.roots:
            r = (u-1)//3
            terms.append(c.multiply(prefix, c.node(("partition", r))))
            prefix = c.multiply(prefix, c.add(*(c.node(("variable", r, a)) for a in self.labels(r))))
        return c, c.minus(c.add(*terms))


def evaluate_certificate(nodes, root, rows, assigned, prime):
    """Check every basic relation's literal address, linearity in the relations, degree and mass."""
    atoms = {r: legal_atoms(row) for r, row in rows.items()}
    table = []
    for op, *args in nodes:
        if op == "integer":
            value, = args
            item = value, 0, abs(value), 0
        elif op == "variable":
            r, a = args
            assert a in atoms[r]
            item = assigned[r, a], 1, 1, 0
        elif op == "partition":
            r, = args
            item = 1-sum(assigned[r, a] for a in atoms[r]), 1, 8, 1
        elif op == "row_product":
            r, a, b = args
            assert a in atoms[r] and b in atoms[r]
            item = assigned[r, a]*(assigned[r, b]-int(a == b)), 2, 1+int(a == b), 1
        elif op == "conflict":
            r, a, s, b = args
            assert a in atoms[r] and b in atoms[s]
            assert any(abs(v) == abs(w) and ((a >> i) ^ (b >> j)) & 1
                       for i, v in enumerate(rows[r]) for j, w in enumerate(rows[s]))
            item = assigned[r, a]*assigned[s, b], 2, 1, 1
        elif op == "add":
            values, degrees, bounds, charges = zip(*(table[j] for j in args))
            assert min(charges) == max(charges)
            item = sum(values), max(degrees), sum(bounds), charges[0]
        else:
            assert op == "multiply"
            values, degrees, bounds, charges = zip(*(table[j] for j in args))
            assert sum(charges) <= 1
            item = prod(values), sum(degrees), prod(bounds), sum(charges)
        value, degree, bound, charge = item
        table.append((value % prime, degree, bound, charge))
    value, degree, bound, charge = table[root]
    assert charge == 1 and value == prime-1
    return degree, bound
