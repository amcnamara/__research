"""Exact Pauli transports and twirled star traces on the masked product torus."""

from collections import Counter
from itertools import combinations, product
from random import Random

from masked_clause_cut_laws import Torus, row_basis


# (x,z,p) denotes i**p X**x Z**z on two qubits.
IDENTITY = (0, 0, 0)
NEGATIVE = (0, 0, 2)
SQUARE = (((1,0,0), (2,0,0), (3,0,0)),
          ((0,2,0), (0,1,0), (0,3,0)),
          ((1,2,0), (2,1,0), (3,3,2)))
PATHS = ("31 21", "31 30 20 23", "31 01 02 03",
         "33 32 22 21", "33 23", "33 03",
         "11 21", "11 12 13 23", "11 10 00 03")


def multiply(u, v):
    x, z, p = u
    a, b, q = v
    return x ^ a, z ^ b, (p + q + 2*(z & a).bit_count()) % 4


def fold(operators):
    out = IDENTITY
    for op in operators:
        out = multiply(out, op)
    return out


def signed(u, bit):
    x, z, p = u
    return x, z, (p+2*bit) % 4


def install(torus):
    k = torus.k
    edges = {frozenset(e): n for n, e in enumerate(torus.edges)}
    out = [IDENTITY]*len(edges)
    interiors = set()
    ends = set()
    for index, path in enumerate(PATHS):
        stops = [tuple(map(int, p)) for p in path.split()]
        complete = [stops[0]]
        for u, v in zip(stops, stops[1:]):
            axis = int(u[1] != v[1])
            assert u[1-axis] == v[1-axis]
            if abs(u[axis]-v[axis]) == 3:
                coords = list(range(4, k))
                if u[axis] == 0:
                    coords.reverse()
                for c in coords:
                    q = list(u)
                    q[axis] = c
                    complete.append(tuple(q))
            complete.append(v)
        assert not interiors.intersection(complete)
        assert not ends.intersection(complete[1:-1])
        interiors.update(complete[1:-1])
        ends.update((complete[0], complete[-1]))
        for u, v in zip(complete, complete[1:]):
            n = edges[frozenset((u, v))]
            assert out[n] == IDENTITY
            out[n] = SQUARE[index//3][index%3]
    assert len(ends) == 6
    return out, edges


def charges(torus, ops):
    q = {}
    for v, star in torus.stars.items():
        values = [ops[e] for e in star]
        assert all(multiply(a, b) == multiply(b, a) for a, b in combinations(values, 2))
        sign = fold(values)
        assert sign in (IDENTITY, NEGATIVE)
        q[v] = int(sign == NEGATIVE)
    return q


def loop_controls(k):
    torus = Torus(k)
    base, edges = install(torus)
    assert [v for v, bit in charges(torus, base).items() if bit] == [(0, 3)]
    rng = Random(927*k)
    count = 0
    for odd, _ in product((False, True), range(4)):
        assignment = [signed(u if odd else IDENTITY, rng.randrange(2)) for u in base]
        total = sum(charges(torus, assignment).values()) % 2
        assert bool(total) == odd
        for i, j in sorted(torus.vertices):
            # The dual vertex names the face with bottom-left primal corner (i,j).
            h = fold(assignment[edges[frozenset((((i+t+1)%k, j),
                              ((i+t+1)%k, (j+1)%k)))]] for t in range(k))
            v = fold(assignment[edges[frozenset(((i, (j+t+1)%k),
                              ((i+1)%k, (j+t+1)%k)))]] for t in range(k))
            assert multiply(h, v) == signed(multiply(v, h), total)
            count += 1
    return count


def projectors(torus, ops, vertex):
    # P(mask) is returned as a Pauli sum with denominator 16 suppressed.
    star = [ops[e] for e in torus.stars[vertex]]
    prods = [fold(op for j, op in enumerate(star) if t >> j & 1) for t in range(16)]
    out = {}
    for mask in range(16):
        coeffs = Counter(signed(op, (mask & t).bit_count() % 2) for t, op in enumerate(prods))
        terms = {}
        for x, z in {(x, z) for x, z, _ in coeffs}:
            for p in (0, 1):
                value = coeffs[x,z,p] - coeffs[x,z,p+2]
                if value:
                    terms[x,z,p] = value
        out[mask] = terms
    return out


def trace_product(a, b):
    value = 0
    for (x, z, p), c in a.items():
        for (u, v, q), d in b.items():
            if (x, z) == (u, v):
                phase = multiply((x,z,p), (u,v,q))[2]
                assert phase in (0,2)
                value += c*d*(1 if phase == 0 else -1)
    return value


def cycle_basis(torus):
    rows = row_basis(torus.row(v) for v in torus.vertices)
    pivots = {row.bit_length()-1 for row in rows}
    values = []
    for i in range(len(torus.edges)):
        if i not in pivots:
            seed = 1 << i
            pivot_bits = sum(1 << (r.bit_length()-1) for r in rows if seed & r)
            values.append(seed | pivot_bits)
    assert all((u & torus.row(v)).bit_count() % 2 == 0 for u in values for v in torus.vertices)
    return values


def twirl_controls():
    torus = Torus(4)
    ops, _ = install(torus)
    q = charges(torus, ops)
    basis = cycle_basis(torus)
    stars = {v: projectors(torus, ops, v) for v in torus.vertices}
    checked = 0
    for v, w in combinations(sorted(torus.vertices), 2):
        seen = torus.stars[v] + torus.stars[w]
        def restrict(u):
            return sum(((u >> e) & 1) << j for j, e in enumerate(seen))
        translations = {0}
        for r in map(restrict, basis):
            translations |= {u ^ r for u in translations}
        legal = set()
        raw = {}
        for atom in range(256):
            a, b = atom % 16, atom // 16
            ok = a.bit_count() % 2 == q[v] and b.bit_count() % 2 == q[w]
            ok &= all((atom >> j ^ atom >> l) & 1 == 0 for j, l in combinations(range(8), 2)
                      if seen[j] == seen[l])
            value = trace_product(stars[v][a], stars[w][b])
            assert value >= 0 and (ok or value == 0)
            if ok:
                legal.add(atom)
                raw[atom] = value
        target = next(iter(legal))
        assert {target ^ r for r in translations} == legal
        assert sum(raw.values()) == 256
        for atom in legal:
            assert sum(raw[atom ^ r] for r in translations) == 256
            checked += 1
    return checked


if __name__ == '__main__':
    print('Even and odd charge loop relations at every basepoint:',
          sum(loop_controls(k) for k in (4, 5, 7, 12)))
    print('Joint atom probabilities after full circulation projection:', twirl_controls())
