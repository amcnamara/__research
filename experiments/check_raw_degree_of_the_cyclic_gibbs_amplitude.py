"""Native loss checks, exact raw projections, local transforms and tilted cost certificates."""

from fractions import Fraction as F
from math import prod
from random import Random

from check_winding_at_signed_five_row_junctions import conditional_atom
from parity_scores_at_five_row_junctions import COLD, thermal_table
from raw_bit_degree_for_independent_or_clauses import walsh_transform
from raw_degree_of_the_cyclic_gibbs_amplitude import (
    ProjectedGibbsCycle, kinetic_boundaries, perron_interval, tilt_certificate,
)


def local_transform(n, signed, rng):
    """Replay the ground-state edge form on rational amplitudes for all raw cube edges."""
    local = (1, 5, 7, 13)
    signs = [(5*i+3) % 8 if signed else 0 for i in range(n)]
    amplitudes = []
    for x in range(1 << n):
        corners = [sum(((x >> ((i+k) % n)) & 1) << k for k in range(3)) for i in range(n)]
        amplitudes.append(prod(local[(c ^ s).bit_count()] for c, s in zip(corners, signs)))
    witness = [sum(1-F(amplitudes[x ^ (1 << i)], a) for i in range(n))/2
               for x, a in enumerate(amplitudes)]
    assert all(mask.bit_count() <= 5 or v == 0 for mask, v in enumerate(walsh_transform(witness)))
    checks = 0
    for vector in (amplitudes, [rng.randrange(-6, 7) for _ in amplitudes],
                   [(-1)**x.bit_count() for x in range(1 << n)]):
        kinetic = edge_form = F(0)
        for x, a in enumerate(amplitudes):
            for i in range(n):
                y = x ^ (1 << i)
                if x < y:
                    kinetic += F((vector[x]-vector[y])**2, 2)
                    edge_form += F(a*amplitudes[y], 2)*(F(vector[x], a)-F(vector[y], amplitudes[y]))**2
                    checks += 1
        diagonal = sum(f*v*v for f, v in zip(witness, vector))
        assert kinetic-diagonal == edge_form >= 0
        if vector is amplitudes:
            assert edge_form == 0
    return checks


def raw_and_native(n, d, decorated, rng):
    model = ProjectedGibbsCycle(n, d, decorated)
    assert all((1-F(1, 1 << (4*n)))**2*h <= a*a <= h for a, h in zip(model.roots, model.heights))
    amplitudes = [prod(model.roots[sum((x >> (v-1)) & 1 for v in row)] for row in model.rows)
                  for x in range(1 << n)]
    coefficients = walsh_transform(amplitudes)
    direct = walsh_transform([v if s.bit_count() <= d else 0 for s, v in enumerate(coefficients)])
    norm = sum(v*v for v in direct)
    for x, v in enumerate(direct):
        assert model.raw_atom(x) == v*v/norm
    for _ in range(2):
        full = model.draw_native(rng)
        source = {i+1: full[i+1] for i in range(n)}
        x = sum(b << (i-1) for i, b in source.items())
        energy = conditional_atom(model.rows, source, full, decorated, COLD)
        w = prod(model.heights[sum(source[v] for v in row)] for row in model.rows)
        assert model.native_atom(full) == direct[x]**2/norm*COLD**energy/((1 << (n+1))*w)
    return len(direct), 2*(19+6*decorated)*n


def perron_replay(heights, r):
    lo, hi = perron_interval(heights, r)
    # Recompute later component ratios directly with the native rational transfer.
    row = [F(1)]*4
    for _ in range(19):
        previous = row
        row = [sum(heights[s.bit_count()+c]/heights[3]*r**(1-c)*previous[2*(s % 2)+c]
                   for c in (0, 1)) for s in range(4)]
    assert all(lo <= a/b <= hi for a, b in zip(row, previous))


def main():
    rng = Random(14579)
    edges = sum(local_transform(n, signed, rng) for n in (4, 6, 7) for signed in (False, True))
    atoms = printed = 0
    for dec in (False, True):
        heights = thermal_table(dec)
        if dec:
            bounds = F(28332049932, 10**11), F(28332049935, 10**11)
            r, z, degree, norm = F(9, 20), F(14, 25), F(747, 2500), F(79537591, 10**8)
        else:
            bounds = F(22869947, 10**8), F(22869953, 10**8)
            r, z, degree, norm = F(1, 2), F(49, 100), F(151, 625), F(77271887, 10**8)
        intervals = kinetic_boundaries(heights)
        assert all(bounds[0] < lo <= hi < bounds[1] for lo, hi in intervals)
        perron_replay(heights, F(1))
        perron_replay(heights, r)
        lower, upper = tilt_certificate(heights, r, z, degree, norm, F(40001, 40000))
        print('decorated', dec, 'kinetic enclosure', list(map(float, bounds)),
              'full cost through', float(degree), 'tilted and untilted roots', float(lower), float(upper))
        for n, d in ((3, 0), (4, 1), (5, 2), (6, 3), (5, 5)):
            count, rows = raw_and_native(n, d, dec, rng)
            atoms += count
            printed += rows
    print('edge-square comparisons', edges, 'kinetic boundary pairs', 32,
          'raw Walsh atom scores', atoms, 'full draws', 20, 'printed rows', printed)


if __name__ == '__main__':
    main()
