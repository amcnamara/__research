"""Two coprime odd moving charges. Recompute once at a tentative bit.

The large source is counted literally. The smaller source exercises the
same linear systems after a random relabeling and deletion of redundant
tags. The asymptotic negative uses the giant-component argument, not an
extrapolation of the ranks on the small controls.
"""
from itertools import combinations, product
from math import gcd
from random import Random

from normalized_cubic_slices_on_a_signed_three_sat_input import Program, direction, holds
from moving_a_ternary_charge_past_a_prescribed_cubic_probe import torus
from modular_transport_from_three_diagonal_bits import collect, eliminate, record


class TwoTori(Program):
    def __init__(self, n, sign, half):
        self.sign = sign
        self.rows, self.where, self.owner = [], [], [None]+[0]*7
        self.col, self.adj, self.edges = torus(n)
        a, c = next(e for e in self.edges if tuple(map(self.col, e)) == (0, 1))
        self.first = a, c
        for v in product(range(2), repeat=3):
            if any(v):
                self.put(0, tuple(-(i+3) if bit else i+3 for i, bit in enumerate(v)))
        self.put(0, (1, 2 if sign else -2, 3))
        for row in ((-1, 6, 7), (1, -6, 3), (1, -7, 3), (-6, -7, 3)):
            self.put(0, row)
        self.canonical = {1: 0, 2: sign, 3: 0, 4: 0, 5: 0, 6: 0, 7: 0}

        def group(v, q):
            owner = q, v
            g = tuple(self.new(owner) for _ in range(q))
            self.canonical.update({x: int(i == 0) for i, x in enumerate(g)})
            for x, y in combinations(g, 2):
                self.put(owner, (-x, -y, 3))
            if q == 3:
                self.put(owner, g)
            else:
                x = g[0]
                for y in g[1:-1]:
                    z = self.new(owner)
                    self.canonical[z] = 1
                    for row in ((x, y, -z), (-x, z, 3), (-y, z, 3), (-x, -y, 3)):
                        self.put(owner, row)
                    x = z
                self.put(owner, (x, g[-1], 3))
                self.put(owner, (-x, -g[-1], 3))
            return g

        for switch, q in ((6, 3), (7, 5)):
            real = {e: group(e[0], q) for e in self.edges}
            shift = group(a, q)
            for e, ports in real.items():
                self.put((q, e[0]), (switch, ports[0], 3))
            for j, w in enumerate(real[self.first]):
                self.put((q, a), (switch, -w, shift[j]))
                self.put((q, a), (-switch, -w, shift[j-1]))
            for v, nei in self.adj.items():
                es = [tuple(sorted((v, w), key=self.col)) for w in nei.values()]
                names = [shift if e == self.first and v == a else real[e] for e in es]
                for colors in product(range(q), repeat=3):
                    if sum(direction(v, e)*i for e, i in zip(es, colors)) % q:
                        self.put((q, v), tuple(-g[i] for g, i in zip(names, colors)))
        if (self.n+len(self.rows)) % 2 == 0:
            self.put(0, self.rows[0])
        free = [self.new(0) for _ in range(4*half)]
        for i in range(len(free)):
            self.put(0, (1, 3, -free[i ^ int(i >= 2*half)]))
        self.canonical.update(dict.fromkeys(free, 0))
        assert (self.n+len(self.rows)) % 2 == 1
        assert all(holds(row, self.canonical) for row in self.rows)


def input_tables(p):
    r = list(range(2*p.n+7*len(p.rows)))
    Random(135).shuffle(r)
    names = p.labels()
    seen = set()
    out = {}
    for k, row in enumerate(p.rows):
        start = 2*p.n+7*k
        bits = [abs(x) for x in row]
        ix = [r[2*i-1] for i in bits]
        block = names[start:start+7]
        assert all(holds(row, z) for z in block)
        record(out, ix, [tuple(z[x] for x in bits) for z in block])
        if max(row) > 0:
            continue
        for i, j in combinations(range(3), 2):
            pair = tuple(sorted((ix[i], ix[j])))
            if pair in seen:
                continue
            seen.add(pair)
            loc, = [t for t, a in enumerate(block) if a[bits[i]] and a[bits[j]]]
            record(out, pair+(r[start+loc],),
                   [(u, v, u*v) for u, v in product(range(2), repeat=2)])
    word = {i: int(z.items() <= p.canonical.items()) for i, z in zip(r, names, strict=True)}
    assert all(tuple(word[x] for x in s) in g for s, g in out.items())
    record(out, (r[3],), [(1-p.sign,)])
    return out, r[11]


def comparison(n, sign):
    p = TwoTori(n, sign, 32)
    tables, i = input_tables(p)
    print("side, true bit, variables, clauses, labels, tables", n, sign,
          p.n, len(p.rows), len(p.labels()), len(tables))
    for pick in (None, 0, 1):
        trial = tables.copy()
        if pick is not None:
            record(trial, (i,), [(pick,)])
        e, a, l = collect(trial, shorten=True)
        result = [eliminate(e+a+l, q) for q in (3, 5)]
        print('pin, partitions, lifts, field results', pick, len(a), len(l), result)
        assert [ok for ok, _ in result] == [pick != 1, pick != 0]


def main():
    for s in (0, 1):
        comparison(4, s)
        p = TwoTori(10, s, 32)
        size = 2*p.n+7*len(p.rows)
        print('full torus', s, p.n, len(p.rows), size)
        assert 64*size <= 1 << 32
    # Any four-owner count denominator divides q^12. Use both lifted
    # counts, with a fixed integer combination giving a normalized table.
    a, b = 3**12, 5**12
    c = pow(a, -1, b)
    d = (1-a*c)//b
    assert gcd(a, b) == 1 and a*c+b*d == 1
    print('signed coefficients on the two scaled tables', c, d)


if __name__ == '__main__':
    main()
