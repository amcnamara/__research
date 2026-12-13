"""A common integer in two *projections* of the same numbered bits.

A field linearization has one variable for each squarefree monomial of
size <= 4. A projection with exactly one full signed relation determines
the orientation of any supplied tuple of representatives up to global
complement. The bound on the integer uses a separate real calculation.
"""
from itertools import combinations, product

from global_moment_test_for_a_prescribed_cubic_syndrome import pin_tests, gram_screen
from modular_transport_from_three_diagonal_bits import EmptyTable


class Space:
    """Sparse field rows r with sum r[A] m[A] = 0 and m[()] = 1."""

    def __init__(self, prime, retain=()):
        assert prime in (3, 5)
        self.q = prime
        self.retain = set(retain)
        self.rows = {}

    def order(self, term):
        return (0 if not term else
                1 if len(term) == 1 and term[0] in self.retain else 2,
                len(term), term)

    def add(self, row):
        q = self.q
        row = {i: a % q for i, a in row.items() if a % q}
        while row:
            i = max(row, key=self.order)
            if not i:
                raise EmptyTable
            if i not in self.rows:
                scale = pow(row[i], -1, q)
                self.rows[i] = {j: a*scale % q for j, a in row.items()}
                return
            c = row[i]
            for j, a in self.rows[i].items():
                v = (row.get(j, 0)-c*a) % q
                if v:
                    row[j] = v
                else:
                    row.pop(j, None)

    def on(self, ids):
        ids = tuple(ids)
        assert len(ids) == len(set(ids)) and ids
        p = Space(self.q, ids)
        for row in self.rows.values():
            p.add(row)
        return [row for i, row in p.rows.items() if p.order(i)[0] == 1]

    def signed(self, ids):
        rows = self.on(ids)
        if len(rows) != 1:
            return None
        return orient(rows[0], ids, self.q)


def orient(row, ids, q):
    """p_i with sign +, 1-p_i with sign -. The first sign is always +."""
    if {k for k in row if k} != {(i,) for i in ids}:
        return None
    scale = pow(row[ids[0],], -1, q)
    v = tuple(scale*row[i,] % q for i in ids)
    if not set(v) <= {1, q-1}:
        return None
    signs = tuple(1 if z == 1 else -1 for z in v)
    return signs, (signs.count(-1)-scale*row.get((), 0)) % q


def monomials(s, d):
    for k in range(d+1):
        yield from combinations(s, k)


def local(good, size, d, q):
    """Nullspace of the degree-d evaluations, by forward elimination."""
    coords = list(monomials(range(size), d))
    basis = {}
    for values in good:
        a = [int(all(values[j] for j in t)) for t in coords]
        for i in sorted(basis):
            if a[i]:
                a = [(x-a[i]*z) % q for x, z in zip(a, basis[i])]
        if any(a):
            i = next(j for j, x in enumerate(a) if x)
            basis[i] = [x*pow(a[i], -1, q) % q for x in a]
    for j in range(len(coords)):
        if j not in basis:
            v = [int(i == j) for i in range(len(coords))]
            for i in sorted(basis, reverse=True):
                v[i] = -sum(a*b for a, b in zip(basis[i], v)) % q
            yield {s: x for s, x in zip(coords, v) if x}


def moments(tables, q):
    """Reference all-scope calculation, polynomial but intentionally large."""
    names = sorted({i for s in tables for i in s})
    p = Space(q)
    for s, good in tables.items():
        if not good:
            raise EmptyTable
        for d in range(1, len(s)+1):
            for relation in local(good, len(s), d, q):
                for factor in monomials(names, min(2, 4-d)):
                    row = {}
                    for idx, a in relation.items():
                        term = tuple(sorted(set(factor).union(s[i] for i in idx)))
                        row[term] = row.get(term, 0)+a
                    p.add(row)
    return p


def project_signed(tables, support, prime):
    return moments(tables, prime).signed(support)


def progressions(length):
    """No supplied demand count, first label, graph or sign."""
    for start in range(length):
        for end in range(start, length, 2):
            yield tuple(range(start, end+1, 2))


def totals(length, projections):
    return [w for w in range(length+1)
            if all(w % q == v[1] for q, v in projections.items())]


def settle(tables, length, ids, projections, stats):
    """A decline leaves the trial live. A rejection uses a shared sum."""
    if not projections or any(v is None for v in projections.values()):
        return True
    signs = next(iter(projections.values()))[0]
    if any(v[0] != signs for v in projections.values()):
        return True
    literals = tuple((i, int(s == 1)) for i, s in zip(ids, signs, strict=True))
    values = totals(len(ids), projections)
    stats['support'], stats['literals'], stats['values'] = ids, literals, values
    for w in values:
        stats[w] = {}
        if gram_screen(tables, length+1, stats[w], total=(literals, w)):
            return True
    return False


def trial(tables, length, stats, candidates=None, primes=(3, 5)):
    if tables is None:
        stats['reason'] = 'binary'
        return False
    try:
        fields = {q: moments(tables, q) for q in primes}
        choices = progressions(length) if candidates is None else candidates
        for ids in choices:
            ids = tuple(ids)
            if not ids or min(ids) < 0 or max(ids) >= length or len(set(ids)) != len(ids):
                raise ValueError('invalid support')
            signed = {q: field.signed(ids) for q, field in fields.items()}
            if not settle(tables, length, ids, signed, stats):
                stats['reason'] = 'shared integer'
                return False
    except EmptyTable:
        stats['reason'] = 'inconsistent field'
        return False
    return True


def read_projection(tensor, marker, stats):
    length = max(max(m) for m in tensor)+1
    live = []
    for bit in range(2):
        stats[bit] = {}
        if trial(pin_tests(tensor, marker, bit), length, stats[bit]):
            live.append(bit)
    return live[0] if len(live) == 1 else None
