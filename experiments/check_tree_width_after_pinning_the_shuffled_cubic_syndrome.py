"""Pinned coordinate slices. The large check uses compressed scalar rows only."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product

import numpy as np

from check_rechecking_the_cubic_encoder_after_a_tentative_sat_pin import (
    Pigeons, exponents, qsize, representatives,
)
from witness_pencils import rank


def evaluations(powers, exponent, indices):
    q = len(powers)
    if exponent is None:
        return [int(i == 0) for i in indices]
    return [int(powers[(exponent*i) % (q-1)]) for i in indices]


def binary_forms(columns, m):
    return [sum(((x >> b) & 1) << i for i, x in enumerate(columns))
            for b in range(m)]


def dummy(row, first, u):
    return sum(((row >> (first+2*i) ^ row >> (first+2*i+1)) & 1) << i for i in range(u))


def dummy_basis(powers, exponent, first, u):
    block = evaluations(powers, exponent, range(first, first+2*u))
    return binary_forms([a ^ b for a, b in zip(block[::2], block[1::2])],
                        len(powers).bit_length()-1)


def histogram(m):
    """Multiplicities of the free-toggle vectors for u >= 2m, first > 0."""
    q = 1 << m
    _, degrees = representatives(m)
    orbits = Counter(map(int, degrees))
    zero = 2*q
    freq = Counter()
    for d, number in orbits.items():
        per = d*(q >> d)
        zero += number*per
        freq[per] += number*((1 << d)-1)
    assert zero+sum(t*h for t, h in freq.items()) == q*q
    bad = 2*zero*q*q-zero*zero+sum(t*t*h for t, h in freq.items())
    return orbits, zero, freq, bad


def xor_support(v, u):
    """Bits of the affine selector evaluations, indexed by u-bit settings."""
    return sum(((v & x).bit_count() & 1) << x for x in range(1 << u))


def tiny():
    # All 256 scalar rows on one fixed binary block and ten toggled blocks.
    # The field is for an alias test. It does not meet the distance premise.
    m, first, u = 4, 2, 10
    q = 1 << m
    powers = exponents(m)
    rows = Counter()
    full = {}
    for j in [None, *range(q-1)]:
        v = binary_forms(evaluations(powers, j, range(first+2*u)), m)
        forms = [0]
        for f in v:
            forms += [x ^ f for x in forms]
        rows.update(forms)
        if j is not None:
            orbit = {(j << i) % (q-1) for i in range(m)}
            if len(orbit) == m:
                for f in forms[1:]:
                    full[f] = min(orbit)
    w = {x: dummy(x, first, u) for x in rows}
    counts = Counter()
    for x in rows:
        counts[w[x]] += rows[x]
    _, zero, freq, bad = histogram(m)
    assert counts.pop(0) == zero and Counter(counts.values()) == freq
    assert bad == sum(rows[x]*rows[y] for x in rows for y in rows
                      if not w[x] or not w[y] or w[x] == w[y])
    assert all(sum(w[y] == w[x] for y in rows) == 1 for x in full)
    clean = set()
    for x, y, z in combinations_with_replacement(sorted(full), 3):
        if len({full[x], full[y], full[z]}) != 3:
            continue
        a, b, c = w[x], w[y], w[z]
        if all(t and t not in counts for t in (a ^ b, b ^ c, c ^ a, a ^ b ^ c)):
            clean.add((x, y, z))
    assert clean
    all_bits = (1 << (1 << u))-1
    for tag in range(2):
        selector = (1 << tag) + sum(1 << (first+2*i) for i in range(u))
        wt = {f: xor_support(w[f], u) ^ (all_bits if (f & selector).bit_count() % 2 else 0)
              for f in rows}
        seen = defaultdict(list)
        for t in combinations_with_replacement(sorted(rows), 3):
            v = wt[t[0]] & wt[t[1]] & wt[t[2]]
            # Complementary Boolean functions have the same normalized pattern.
            seen[min(v, v ^ all_bits)].append(t)
        aliases = 0
        for pat, triples in seen.items():
            if any(t in clean for t in triples):
                assert len(triples) == 1
                assert min(pat.bit_count(), (1 << u)-pat.bit_count()) == 1 << (u-3)
            elif len(triples) > 1 and pat:
                aliases += 1
        assert aliases
        print("toy tag, all scalar triples, clean triples, ambiguous classes",
              tag, sum(map(len, seen.values())), len(clean), aliases)


def large():
    u = 64
    old = 63366
    q = qsize(old+2*u)
    m = q.bit_length()-1
    assert m == 22 and q == 4194304 and u >= 2*m+12
    powers = exponents(m)
    orbits, zero, _, bad = histogram(m)
    assert orbits == {2: 1, 11: 186, 22: 190557}
    assert (zero, bad) == (18868222, 663866780756532547624)
    assert 512*bad <= 4*q**4
    print("orbits by degree, zero restrictions, bad ordered pairs", orbits, zero, bad)
    pair = [dummy_basis(powers, i, old, u)[i-1] for i in (1, 2)]
    assert int(powers[1]) == 2 and int(powers[2]) == 4 and rank(pair) == 2
    # The receiving test needs a specified third point, not only a large slice.
    last = dummy_basis(powers, 3, old, u)
    assert int(powers[3]) == 8
    assert rank(pair+last[:10]) == 12 and rank(pair+last) == 24
    print("paired ranks with ten and twenty-two forms at 8", rank(pair+last[:10]), rank(pair+last))
    for sign in range(2):
        family = Pigeons(sign)
        true, names = family.genuine(), family.labels()
        assert len(names) == old and true[2] == sign
        base = [j for j, record in enumerate(names) if all(true[i] == b for i, b in record.items())]
        base.extend(range(old, old+2*u, 2))
        # On each orientation, all four choices of these two factors occur.
        constants = [int(np.bitwise_xor.reduce(evaluations(powers, i, base))) >> (i-1) & 1
                     for i in (1, 2)]
        samples = {tuple(b ^ ((f & x).bit_count() & 1) for f, b in zip(pair, constants))
                   for x in [0]+[1 << i for i in range(u)]}
        samples |= {tuple(c ^ d ^ e for c, d, e in zip(a, b, constants))
                    for a, b in product(samples, repeat=2)}
        assert len(samples) == 4
        print("true pin, affine constants at chosen pair", sign, constants)
    for size in (63, 255):
        for side in range(2):
            sample = [f for i in range(1, size+1) if (int(powers[i]) & 1) == side
                      for f in dummy_basis(powers, i, old, u)]
            r = rank(sample+pair)-rank(pair)
            assert r == (44 if (size, side) == (63, 1) else 62)
            print("point prefix, parity, tested forms, rank on the two-factor slice",
                  size, side, len(sample), r)
    # Each full half has at least L points and all binary forms except zero.
    # Root counting therefore gives the entire scalar span on each side.
    assert q//2 >= old+2*u
    for m in range(22, 68, 2):
        q = 1 << m
        # Nongeneric fraction <= (6 sqrt(Q)+3+3m)/Q + 4/4096.
        assert 512*(6*(1 << (m//2))+3+3*m)*4096 + 512*4*q <= 3*q*4096
    assert 2**(u-18) == 70368744177664


def price(columns):
    """For every balanced split check all rectangle fibers of this code."""
    n = len(columns)
    d = rank(columns)
    rows = {sum(((x & f).bit_count() & 1) << i for i, f in enumerate(columns))
            for x in range(1 << max(columns).bit_length())}
    assert len(rows) == 1 << d
    distribution = Counter()
    for mask in range(1, 1 << n, 2):
        if not n <= 3*mask.bit_count() <= 2*n:
            continue
        left = [f for i, f in enumerate(columns) if mask >> i & 1]
        right = [f for i, f in enumerate(columns) if not mask >> i & 1]
        shared = rank(left)+rank(right)-d
        fibers = defaultdict(set)
        for row in rows:
            fibers[row & mask].add(row & ~mask)
        blocks = Counter(map(frozenset, fibers.values()))
        # For an affine code the nonempty neighbor sets are equal or disjoint.
        assert sum(map(len, blocks)) == len(set().union(*blocks))
        assert len(blocks) == 1 << shared
        assert all(len(b)*m == 1 << (d-shared) for b, m in blocks.items())
        distribution[shared] += 1
    print("columns, balanced cuts by shared dimension", n, dict(distribution))
    return min(distribution)


def cuts():
    # One linked plane after pinning has two free bits and three repeated pairs.
    assert price([1, 1, 2, 2, 3, 3]) == 1
    # Three independent full-degree field orbits on 12 toggles. Fixing two
    # factors to 1 leaves every evaluation on the third point possible.
    powers = exponents(4)
    es, ds = representatives(4)
    points = [int(x) for x, d in zip(es, ds) if d == 4]
    assert len(points) == 3
    assert rank([v for a in points for v in dummy_basis(powers, a, 2, 12)]) == 12
    assert price(list(range(1, 16))) == 3


if __name__ == "__main__":
    tiny()
    cuts()
    large()
