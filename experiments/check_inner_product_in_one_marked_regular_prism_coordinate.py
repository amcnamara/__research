"""One fixed marked wire, linear reachable syndromes and the exact lifted signs."""

from itertools import product
from random import Random

from check_uniform_repetition_and_ternary_prism_offsets import orthogonal
from reading_a_forced_bit_in_the_phase_of_an_affine_sat_file import (
    linear_basis, nullspace, span,
)
from regular_three_check_amplification_of_binary_tensor_triples import (
    ExactRegular, TernaryLift,
)
from tagged_rings_for_exact_affine_prism_switches import parity


def xor(bits):
    out = 0
    for value in bits:
        out ^= value
    return out


def ip(width, a):
    return parity(a & (a >> (width//2)))


def cube(width, a):
    q = 1 << width
    forms = [x for x in range(q) if parity(x & a)]
    return sum(1 << ((i*q+j)*q+k) for i, j, k in product(forms, repeat=3))


def generator(width):
    """Möbius inversion on the active indices. Drop repeated indices in a moment."""
    q = 1 << width
    cells = {}
    for s in range(1, q):
        if s.bit_count() > 3:
            continue
        cells[s] = xor(cube(width, j) for j in range(1, q) if j & s == j)
    mark = sum(1 << ((q*q+q+(1 << (width//2))) << i) for i in range(width//2))
    return cells, mark


def check_tensors(width):
    cells, mark = generator(width)
    q = 1 << width
    for j in range(q):
        v = cube(width, j)
        assert v == xor(w for s, w in cells.items() if s & j == s)
        assert v.bit_count() == (q**3//8 if j else 0)
        assert parity(v & mark) == ip(width, j)
    kernel = [v for s, v in cells.items() if s.bit_count() > 1]
    assert len(linear_basis(kernel)) == len(kernel)
    counts, minima, active = [0, 0], [None, None], 0
    unit = [1 << j for j in range(width)]
    for x in span(kernel)[1:]:
        h = parity(x & mark)
        counts[h] += 1
        minima[h] = min(minima[h] or q**3, x.bit_count())
        assert 4*x.bit_count() >= 9*(q//2)**3
        before = active
        for k in range(1, q):
            mat = (x >> (q*q*k)) & ((1 << (q*q))-1)
            if not mat:
                continue
            active += 1
            # Here all forms occur, including k. Read each raw matrix entry
            # directly at a pair of unit forms.
            def entry(i, j):
                return (mat >> (i*q+j)) & 1
            assert all(entry(i, k) == entry(i, i) for i in unit)
            assert not entry(k, k)
            rows = [sum(entry(i, j)*j for j in unit) for i in unit]
            assert len(linear_basis(rows)) >= 2
            assert 2*mat.bit_count() >= 3*(q//2)**2
        assert 4*(active-before) >= 3*q
    print("Raw width, kernel counts and minima by sign, active slices",
          width, counts, minima, active)


def small_layout():
    cells, mark = generator(2)
    pairs = [(21, cells[1]), (42, cells[2]), (22, cells[3])]
    h = orthogonal(64, pairs)[:-1] + (1 << 21, 1 << 42)
    assert mark == 1 << 22 and nullspace(64, h) == [cells[3]]
    base = TernaryLift(64, h, mark, 0)
    layout = ExactRegular(base, [(16+j, 32+j, 48+j) for j in range(16)])
    return layout, cells[3]


def check_regular():
    layout, kernel = small_layout()
    n, marker, b, t = layout.size, layout.marker, layout.fixed, layout.t
    assert n == 8*t and layout.k*64 >= 128*b
    # The first four words are pure cubes. The second four differ by the
    # unique nonzero dense kernel word. Add a free weight-two bit pair to
    # every first word before checking the literal syndromes.
    words = [cube(2, a) ^ (kernel*d) for d in range(2) for a in range(4)]
    packed = bytearray(n)
    costs = []
    for i, w in enumerate(words):
        z = layout.lift(w)
        if i < 4:
            z[2*layout.c.unpadded+3:2*layout.c.unpadded+5] = b"\x01\x01"
        assert z[marker] == (ip(2, i & 3) ^ (i >> 2))
        costs.append(sum(z))
        assert layout.k*w.bit_count() <= costs[-1] <= layout.k*w.bit_count()+b
        for j, bit in enumerate(z):
            if bit:
                packed[j] |= 1 << i
    assert max(costs[:4]) <= t and min(costs[4:]) > t and costs[4] > 2*t
    rng = Random(19297)
    deg, file0 = bytearray(n), bytearray(n)
    observed = {}
    total = tally = 0
    for i, (x, y, z) in enumerate(layout.rows()):
        assert len({x, y, z}) == 3
        total += 1
        row = packed[x] ^ packed[y] ^ packed[z]
        if row:
            observed[i] = row
        coin = rng.getrandbits(1)
        for j in (x, y, z):
            deg[j] += 1
            file0[j] ^= coin
        if coin:
            tally ^= row
    assert total == n and set(deg) == {3}
    assert observed == {r+shift: v for r, v in [(61, 0xaa), (62, 0xcc)]
                        for shift in (0, len(layout.c.core))}
    phase0 = xor(p for p, bit in zip(packed, file0) if bit)
    file0[marker] ^= 1
    phase1 = xor(p for p, bit in zip(packed, file0) if bit)
    assert phase0 == tally and phase1 ^ phase0 == 0x78
    print("Final N, t, core, repeat, weights, active rows, signs",
          n, t, b, layout.k, costs, observed, (phase0, phase1))


def check_fourier():
    for m in range(1, 9):
        values = [1-2*ip(2*m, a) for a in range(4**m)]
        for i in range(2*m):
            step = 1 << i
            for a in range(len(values)):
                if a & step:
                    continue
                x, y = values[a], values[a+step]
                values[a], values[a+step] = x+y, x-y
        assert all(v == (1 << m)*(1-2*ip(2*m, j)) for j, v in enumerate(values))
    print("Walsh entries", sum(4**m for m in range(1, 9)))


if __name__ == "__main__":
    check_tensors(2)
    check_tensors(4)
    check_fourier()
    check_regular()
