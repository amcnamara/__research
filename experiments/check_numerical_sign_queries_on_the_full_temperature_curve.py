"""Exact additive cells, threshold tails and independent-block communication controls."""

import cmath
from fractions import Fraction as F
from math import comb, pi, prod
from random import Random

from binary_column_base_packing import pack_copies
from whole_component_pivot_laws import binary_rank


def phase_and_threshold(rng):
    rho = F(3, 4)
    count = 0
    for n in range(3, 11):
        words = range(1 << n)
        difference = [rho**n*(-1)**x.bit_count()/2**n for x in words]
        for k in range(1, n+1):
            exact = sum(d for x,d in zip(words, difference, strict=True) if x.bit_count() >= k)
            assert exact == rho**n * (-1)**k * F(comb(n-1, k-1), 2**n)
            count += 1
        angles = [rng.uniform(-pi, pi) for _ in range(n)]
        numerator = sum(float(p)*cmath.exp(1j*sum(t for j,t in enumerate(angles) if x >> j & 1))
                        for x,p in zip(words, difference, strict=True))
        factorized = float(rho**n)*prod((1-cmath.exp(1j*t))/2 for t in angles)
        assert abs(numerator-factorized) < 1e-12
        # This one exact binary group reply carries the full noiseless parity.
        assert sum(d for x,d in zip(words, difference, strict=True) if x.bit_count() % 2 == 0) == rho**n/2
    return count


def adaptive_cells(rng):
    n, mod = 8, 7
    rho = F(3, 4)
    weights = [rng.randrange(mod) for _ in range(n)]
    notes = {}
    for x in range(1 << n):
        bits = [(x >> j) & 1 for j in range(n)]
        residue = sum(w*b for w,b in zip(weights,bits,strict=True)) % mod
        threshold = sum((j-residue)*b for j,b in enumerate(bits)) >= 0
        cell = residue, threshold
        notes[cell] = notes.get(cell, F(0)) + rho**n*(-1)**sum(bits)/2**n
    # Reconstruct all adaptive leaves from cyclic characteristic functions.
    width = n*(n+mod)+1
    period = 2*width+1
    for residue in range(mod):
        threshold_coeffs = [sum(cmath.exp(-2j*pi*k*y/period) for y in range(width+1))/period
                            for k in range(period)]
        for positive in (False, True):
            delta = 0j
            for h in range(mod):
                coefficient = cmath.exp(-2j*pi*h*residue/mod)/mod
                for k, signed in enumerate(threshold_coeffs):
                    c = signed if positive else int(k == 0)-signed
                    phase = [2*pi*(h*w/mod+k*(j-residue)/period) for j,w in enumerate(weights)]
                    delta += coefficient*c*float(rho**n)*prod((1-cmath.exp(1j*a))/2 for a in phase)
            assert abs(delta-float(notes.get((residue,positive), 0))) < 2e-14
    return len(notes), max(map(abs, notes.values()))


def independent_layouts(rng):
    checks = 0
    for size in range(2, 8):
        for _ in range(16):
            rows = [rng.randrange(1, 1 << size) for _ in range(size+2)]
            rank = binary_rank(rows)
            for copies in (1, 2, 3):
                groups, obstruction = pack_copies(dict(enumerate(rows)), rank, copies, cover=True)
                if groups is None:
                    assert len(obstruction) > copies*binary_rank([rows[i] for i in obstruction])
                else:
                    assert sorted(i for group in groups for i in group) == list(range(len(rows)))
                    assert all(binary_rank([rows[i] for i in group]) == len(group) for group in groups)
                checks += 1
    # Every subset of a constant-weight capped matrix is covered by a basis's incident sites.
    rows = [sum(1 << j for j in rng.sample(range(12), 4)) for _ in range(10)]
    for choose in range(1, 1 << len(rows)):
        part = [row for i,row in enumerate(rows) if choose >> i & 1]
        rank = binary_rank(part)
        cap = max(sum((row >> j) & 1 for row in part) for j in range(12))
        assert len(part) <= rank*cap
    return checks, (1 << len(rows))-1


def rectangles():
    # Two independent halves are coupled only by equality of their parities.
    n, rho = 6, F(3, 4)
    cells = {}
    for x in range(1 << n):
        a, b = x & 7, x >> 3
        first = a.bit_count() >= 2
        reply = b.bit_count() % 2 if first else b < 3
        cell = first, reply
        cells[cell] = cells.get(cell, F(0))+rho**n*(-1)**x.bit_count()/2**n
    for (first, reply), value in cells.items():
        left = sum((-1)**a.bit_count() for a in range(8) if (a.bit_count() >= 2) == first)
        right = sum((-1)**b.bit_count() for b in range(8)
                    if (b.bit_count() % 2 if first else b < 3) == reply)
        assert value == rho**n*left*right/2**n
    return len(cells), max(map(abs, cells.values()))


if __name__ == "__main__":
    rng = Random(871204)
    print("Global threshold coefficients and adaptive numerical transcript cells",
          phase_and_threshold(rng), adaptive_cells(rng), flush=True)
    print("Certified partitions, capped subset tests and interactive rectangle correlations",
          independent_layouts(rng), rectangles(), flush=True)
