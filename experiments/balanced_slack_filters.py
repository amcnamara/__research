"""Exact opposite-weight and hash-collision checks on recolored palette stars."""

from fractions import Fraction
from itertools import permutations, product


def xor_sum(values):
    s = 0
    for value in values:
        s ^= value
    return s


def true_slacks(colors):
    hub, *leaves = colors
    return tuple(int(c not in (hub, leaf)) for leaf in leaves for c in range(3))


def paired_changes(a, omitted, hub):
    pairs = []
    for c in set(range(3)) - {hub}:
        zeros = sorted(i for i in omitted if i % 3 == c and not a[i])
        ones = sorted(i for i in omitted if i % 3 == c and a[i])
        # The involution reverses the two ordered lists.
        pairs.extend(sorted((u, v)) for u, v in zip(zeros, ones))
    return pairs


def fixed_hashes():
    for n in (3, 4):
        # Exhaust all length-n lists of two-bit pair syndrome columns.
        for cols in product(range(4), repeat=n):
            points = [s for s in range(1 << n)
                      if not xor_sum(c for j, c in enumerate(cols) if (s >> j) & 1)]
            assert len(points) >= 2**(n-2)
            yield len(points)


def orbit_check(degree, omitted, labels, odds):
    basis = [0] + [1, 2] * (degree//2)
    passed = 0
    true_rows = 0
    partner_rows = set()
    for perm in permutations(range(3)):
        if perm in partner_rows:
            continue
        twin = (perm[0], perm[2], perm[1])
        partner_rows.add(twin)
        a = true_slacks([perm[c] for c in basis])
        b = true_slacks([twin[c] for c in basis])
        pairs = paired_changes(a, omitted, perm[0])
        assert pairs == paired_changes(b, omitted, perm[0])
        d = len(pairs)
        assert d >= degree-4
        mass = 0
        size = 0
        for bits in product(range(2), repeat=d):
            changed = [i for (i,j), flag in zip(pairs, bits) if flag] + [
                       j for (i,j), flag in zip(pairs, bits) if flag]
            if xor_sum(labels[i] for i in changed):
                continue
            deltas = [int(1-2*a[i]) if i in changed else 0 for i in range(3*degree)]
            assert all(deltas[i] == -(1-2*b[i]) for i in changed)
            assert all(sum(deltas[c::3]) == 0 for c in range(3))
            weight = Fraction(1)
            for z, delta in zip(odds, deltas):
                weight *= z**delta
            mass += weight + 1/weight
            size += 1
        hash_width = max(labels, default=0).bit_length()
        assert size >= 1 << max(0, d-hash_width)
        assert mass >= 2*size
        passed += size
        true_rows += 2
    assert true_rows == 6
    return passed


def triangle_weights():
    coefficients = {}
    for forbidden in product(range(2), repeat=3):
        counts = [0]*4
        for perm in permutations(range(3)):
            counts[sum(a==b for a,b in zip(perm, forbidden))] += 1
        expected = (0,6,0,0) if len(set(forbidden)) == 1 else (2,2,2,0)
        assert tuple(counts) == expected
        coefficients[forbidden] = counts
    for t in (Fraction(0), Fraction(1,4), Fraction(1,2), Fraction(1)):
        mixed = 2*(1+t+t*t)
        assert 1-6*t/mixed == (1-t)**2/(1+t+t*t)
    polynomials = ((0,12,6,8,0,0,1), (2,7,11,4,2,1,0), (2,9,6,7,3,0,0))
    for lips in product(range(3), repeat=3):
        coeff = [0]*7
        for spins in product(range(3), repeat=3):
            internal = sum(spins[i] == spins[(i+1)%3] for i in range(3))
            external = sum(a == b for a,b in zip(spins, lips))
            coeff[internal + external] += 1
        assert tuple(coeff) == polynomials[len(set(lips))-1]
    for t in [Fraction(j,8) for j in range(9)]:
        same, mixed, _ = [sum(a*t**i for i,a in enumerate(poly)) for poly in polynomials]
        assert mixed-same == (1-t)**3*(2+t)*(1+t*t)
        for x,y in product(range(3), repeat=2):
            total = sum(t**sum((int(x==c)+int(y==c)+z[c]-1)**2 for c in range(3))
                        for z in product(range(2), repeat=3))
            assert total == (1+t)**3*(t*(1-t+t*t))**int(x==y)
    return len(coefficients)


if __name__ == '__main__':
    degree = 8
    all_rows = set(range(3*degree))
    total = cases = 0
    for k in range(1, 9):
        for offset in range(3):
            retained = {3*((k*c+offset+j)%degree)+c for c in range(3) for j in (0,1)}
            labels = [((i*i+k*i+offset) >> 1) % 4 for i in range(3*degree)]
            odds = [Fraction(1+(3*i+k)%7, 1+(i+offset)%5) for i in range(3*degree)]
            total += orbit_check(degree, all_rows-retained, labels, odds)
            cases += 1
    h = list(fixed_hashes())
    print('Reweightings and surviving opposite-weight pairs:', cases, total)
    print('All two-bit hash matrices and verified kernel points:', len(h), sum(h))
    print('Private-triangle coefficient tables:', triangle_weights())
