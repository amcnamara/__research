"""Check projective cable roots and spliced peripheral tables over small finite fields."""

from collections import Counter, defaultdict
from itertools import product
from math import gcd


class Field:
    def __init__(self, p, modulus):
        self.p = p
        self.degree = len(modulus) - 1
        self.q = p**self.degree
        self.elements = range(self.q)

        def digits(a):
            return [(a // p**i) % p for i in range(self.degree)]

        def encode(cs):
            return sum((c % p) * p**i for i, c in enumerate(cs))

        def multiply(a, b):
            result = [0] * (2 * self.degree - 1)
            for i, x in enumerate(digits(a)):
                for j, y in enumerate(digits(b)):
                    result[i + j] += x * y
            for k in reversed(range(self.degree, len(result))):
                for i in range(self.degree):
                    result[k - self.degree + i] -= result[k] * modulus[i]
            return encode(result[:self.degree])

        self.add = [[encode([x + y for x, y in zip(digits(a), digits(b))])
                     for b in self.elements] for a in self.elements]
        self.mul = [[multiply(a, b) for b in self.elements] for a in self.elements]
        self.neg = [encode([-x for x in digits(a)]) for a in self.elements]
        self.inv = [0] + [next(b for b in self.elements if self.mul[a][b] == 1)
                          for a in range(1, self.q)]

    def power(self, a, k):
        result = 1
        while k:
            if k % 2:
                result = self.mul[result][a]
            a = self.mul[a][a]
            k //= 2
        return result

    def orbit(self, a):
        out = set()
        while a not in out:
            out.add(a)
            a = self.power(a, self.p)
        return frozenset(out)


def verify_probe(field):
    add, mul, neg, inv = field.add, field.mul, field.neg, field.inv
    ratios = {mul[a][a] for a in range(1, field.q)}
    shifts = {add[2 % field.p][add[neg[r]][neg[inv[r]]]] for r in ratios}
    span = {0}
    for shift in shifts:
        span = {add[x][mul[i][shift]] for x in span for i in range(field.p)}
    expected = field.p if field.q in (4, 9) else field.q
    assert len(span) == expected
    return len(ratios)


class ProjectiveGroup:
    def __init__(self, field):
        self.field = field
        add, mul, neg, inv = field.add, field.mul, field.neg, field.inv
        self.one = (1, 0, 0, 1)

        def canonical(matrix):
            if field.p == 2:
                return matrix
            return min(matrix, tuple(neg[a] for a in matrix))

        self.canonical = canonical
        mats = set()
        for a, b in product(field.elements, repeat=2):
            if a:
                for c in field.elements:
                    d = mul[add[1][mul[b][c]]][inv[a]]
                    mats.add(canonical((a, b, c, d)))
            elif b:
                for d in field.elements:
                    mats.add(canonical((0, b, neg[inv[b]], d)))
        self.elements = mats
        assert len(mats) == field.q * (field.q**2 - 1) // gcd(2, field.q - 1)

    def mul(self, x, y):
        a, b, c, d = x
        e, f, g, h = y
        plus, times = self.field.add, self.field.mul
        return self.canonical((plus[times[a][e]][times[b][g]],
                               plus[times[a][f]][times[b][h]],
                               plus[times[c][e]][times[d][g]],
                               plus[times[c][f]][times[d][h]]))

    def inverse(self, x):
        a, b, c, d = x
        neg = self.field.neg
        return self.canonical((d, neg[b], neg[c], a))

    def power(self, x, n):
        result = self.one
        while n:
            if n % 2:
                result = self.mul(result, x)
            x = self.mul(x, x)
            n //= 2
        return result

    def relative_unipotent(self, m, h):
        """Use the unique trace-two lift I+N, then return [I+hN]."""
        add, mul, neg = self.field.add, self.field.mul, self.field.neg
        if add[m[0]][m[3]] != 2 % self.field.p:
            m = tuple(neg[x] for x in m)
        assert add[m[0]][m[3]] == 2 % self.field.p
        entries = [add[e][mul[h][add[x][neg[e]]]] for x, e in zip(m, self.one)]
        return self.canonical(tuple(entries))


def verify_cable(group):
    f = group.field
    width = f.q**2 - 1
    power = {t: group.power(t, width) for t in group.elements}
    roots = defaultdict(list)
    for t, v in power.items():
        roots[v].append(t)
    remaining = set(group.elements)
    checked = 0
    while remaining:
        m = remaining.pop()
        conj = {group.mul(group.mul(g, m), group.inverse(g)) for g in group.elements}
        remaining.difference_update(conj)
        if m == group.one:
            continue
        unipotent = group.power(m, f.p) == group.one
        cyclic = {group.power(m, j) for j in range(f.p)} if unipotent else set()
        for longitude in group.elements:
            if group.mul(m, longitude) != group.mul(longitude, m):
                continue
            fiber = group.mul(m, power[longitude])
            if not unipotent:
                assert not roots[fiber]
            elif longitude not in cyclic:
                t, = roots[fiber]
                outer_m = group.mul(t, group.inverse(longitude))
                outer_l = group.mul(fiber, group.inverse(power[outer_m]))
                assert (outer_m, outer_l) == (group.inverse(m), group.inverse(longitude))
            checked += 1
    return checked


def verify_splice(group):
    f = group.field
    orbit_set = {f.orbit(a) for a in range(f.p, f.q)}
    unipotents = [m for m in group.elements if m != group.one
                  and group.power(m, f.p) == group.one]
    assert len(unipotents) == f.q**2 - 1
    aut_order = f.degree * f.q * (f.q**2 - 1)
    tables = {}
    slope_checks = 0
    for orbit in orbit_set:
        table = Counter({(m, group.one): 1 for m in group.elements})
        for m in unipotents:
            for h in orbit:
                longitude = group.relative_unipotent(m, h)
                assert (m, longitude) not in table
                table[m, longitude] = f.q * f.degree // len(orbit)
        assert table.total() == len(group.elements) + aut_order
        h = next(iter(orbit))
        for u, v in product(range(f.p), repeat=2):
            if (u, v) != (0, 0):
                assert f.add[u][f.mul[v][h]] != 0
                slope_checks += 1
        tables[orbit] = table
    matches = 0
    for a, b in product(orbit_set, repeat=2):
        left, right = tables[a], tables[b]
        actual = sum(n * right[l, m] for (m, l), n in left.items())
        allowed = f.inv[next(iter(a))] in b
        expected = 1 + (aut_order * f.q * f.degree // len(a) if allowed else 0)
        assert actual == expected
        matches += 1
    return slope_checks, matches


def main():
    fields = [Field(2, [1, 1, 1]), Field(2, [1, 1, 0, 1]),
              Field(2, [1, 1, 0, 0, 1]), Field(3, [1, 0, 1]),
              Field(3, [1, 2, 0, 1]), Field(5, [2, 0, 1]),
              Field(7, [1, 0, 1])]
    probes = sum(verify_probe(f) for f in fields)
    cables = slopes = splices = 0
    for f in fields:
        if f.q in (8, 9, 25):
            group = ProjectiveGroup(f)
            cables += verify_cable(group)
            if f.q != 9:
                s, t = verify_splice(group)
                slopes += s
                splices += t
    print(f"{probes} square-ratio probes on {len(fields)} fields; "
          f"{cables} cable centralizer/root tests; {slopes} nonzero slope residues; "
          f"{splices} complete labeled splice-table pairings.")


if __name__ == "__main__":
    main()
