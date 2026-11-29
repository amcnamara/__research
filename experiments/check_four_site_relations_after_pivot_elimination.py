"""Audit the four-site loss coefficient and decode the grouped signed resolvents."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def binomial(n, k):
    return Fraction(comb(n, k) * 3**(n-k), 4**n)


def price(a, b):
    # E min via cumulative tails, independent of the characteristic-function proof.
    return sum(sum(binomial(a, i) for i in range(k, a+1)) *
               sum(binomial(b, j) for j in range(k, b+1))
               for k in range(1, min(a, b)+1)) / (a+b)


def coefficient():
    # Expose all sixteen exterior words on two rows of opposite pivot signs.
    marginal = {}
    for word in product(range(2), repeat=4):
        first = int(not any(word[:2]))
        second = int(not any(word[2:]))
        marginal[word] = sum(binomial(14, i)*binomial(14, j)*min(i+first, j+second)
                             for i in range(15) for j in range(15)) / 30
    coeff = sum((-1)**sum(w)*v for w, v in marginal.items()) / 16
    assert sum(marginal.values()) / 16 == price(15, 15)
    assert coeff == sum(binomial(14, i)**2 for i in range(15)) / 480
    assert price(15, 15) - coeff < Fraction(3, 32) < price(15, 15)
    assert price(14, 15) < Fraction(3, 32)
    return coeff


def allowed_relations(rows, pivots):
    stars = defaultdict(lambda: ([], []))
    for row in rows:
        d, = [s for s in row if abs(s) in pivots]
        stars[abs(d)][d < 0].append(tuple(s for s in row if abs(s) != abs(d)))
    banned = defaultdict(set)
    for plus, minus in stars.values():
        for left, right in product(plus, minus):
            literals = sorted(left+right, key=abs)
            scope = tuple(map(abs, literals))
            assert len(set(scope)) == 4
            banned[scope].add(sum((v < 0) << j for j, v in enumerate(literals)))
    return stars, {s: set(range(16))-b for s, b in banned.items()}


def extend(rows, pivots):
    stars, relations = allowed_relations(rows, pivots)
    coordinates = {site: index for index, site in enumerate(
        sorted({site for scope in relations for site in scope}))}
    basis = {}
    for scope, allowed in relations.items():
        if not allowed:
            return 'infeasible', {}
        anchor = min(allowed)
        normals = [t for t in range(1, 16)
                   if all(((t & (x ^ anchor)).bit_count() % 2) == 0 for x in allowed)]
        if len(allowed)*(len(normals)+1) != 16:
            return 'nonaffine', {}
        for t in normals:
            mask = sum(1 << coordinates[site] for j, site in enumerate(scope) if t >> j & 1)
            rhs = (t & anchor).bit_count() % 2
            while mask:
                k = mask.bit_length()-1
                if k not in basis:
                    basis[k] = mask, rhs
                    break
                other, bit = basis[k]
                mask ^= other
                rhs ^= bit
            if not mask and rhs:
                return 'infeasible', {}
    word = 0
    for k, (mask, rhs) in sorted(basis.items()):
        if (mask & word).bit_count() % 2 != rhs:
            word |= 1 << k

    values = {site: bool((word >> index) & 1) for site, index in coordinates.items()}

    def true(lit):
        return values[abs(lit)] == (lit > 0)

    for pivot, (plus, minus) in stars.items():
        values[pivot] = any(not any(map(true, edge)) for edge in plus)
    assert all(any(map(true, row)) for row in rows)
    return 'perfect', values


def cells(n, copies, flat=False):
    slots = 2*n
    width = (slots-1).bit_length()
    vectors = [(1 << (width+1)) | (j << 1) | i for j in range(slots) for i in (0, 1)]
    # All columns distinct, with leading bit one, hence any three independent.
    assert all(x ^ y != z for x, y, z in combinations(vectors, 3))
    pivot = copies*len(vectors)+1
    rng = Random(790)
    switches, rows, pivots = {}, [], set()
    for c in range(copies):
        exteriors = [1+c*(len(vectors)-2)+i for i in range(len(vectors))]
        for site in exteriors:
            switches.setdefault(site, rng.randrange(2))
        draws = range(1 << (len(vectors) if flat else width+2))
        for draw in draws:
            pivot += 1
            pivots.add(pivot)
            for j in range(slots):
                row = [pivot if j<n else -pivot]
                for i in (0, 1):
                    key = 2*j+i
                    site = exteriors[key]
                    sign = (draw >> key) & 1 if flat else (draw & vectors[key]).bit_count() % 2
                    sign ^= switches[site] ^ int(i == 1 and j >= n)
                    row.append(-site if sign else site)
                rng.shuffle(row)
                rows.append(tuple(row))
    rng.shuffle(rows)
    return rows, pivots


def main():
    c = coefficient()
    rows, pivots = cells(15, 2)
    _, relations = allowed_relations(rows, pivots)
    assert len(relations) == 450 and all(len(a) == 8 for a in relations.values())
    assert extend(rows, pivots)[0] == 'perfect'
    offset = 1 << 128
    renamed = [tuple(v + (offset if v > 0 else -offset) for v in r) for r in rows]
    assert extend(renamed, {p + offset for p in pivots})[0] == 'perfect'
    # A single 15+15 pivot has only one forbidden corner on each resolvent.
    pivot = min(pivots)
    only = [r for r in rows if pivot in map(abs, r)]
    assert extend(only, {pivot})[0] == 'nonaffine'
    # Literal flat-orbit miniature, checking all exterior words.
    small, heads = cells(2, 1, flat=True)
    stars, _ = allowed_relations(small, heads)
    assert extend(small, heads)[0] == 'infeasible'
    for word in range(256):
        def dead(pair):
            return all(bool(word & (1 << (abs(v)-1))) == (v < 0) for v in pair)
        optimum = sum(min(sum(map(dead, a)), sum(map(dead, b))) for a, b in stars.values())
        assert Fraction(optimum, len(small)) == price(2, 2)
    print(f'29: {float(price(14,15)):.10f}; 30: {float(price(15,15)):.10f}; quartic {c}.')
    print(f'{len(rows)} signed degree-30 rows; {len(pivots)} pivots; {len(relations)} affine tables; '
          f'{len(small)} flat miniature rows on all 256 exterior words.')


if __name__ == '__main__':
    main()
