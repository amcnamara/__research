"""A received five-neighbor source with a square grid minor and signed Horn obstructions."""

from check_physical_sat_words_on_the_235_and_404_clause_sources import physical_six
from check_words_at_growing_physical_sat_matching_deficiency import chain_requests


def tile_body(side, horn_tiles, four_row_tiles):
    if side < 3:
        raise ValueError("use a grid side of at least three")
    n = side**2
    template = chain_requests(1, 0)
    rows = []
    next_site = 8*n
    for tile in range(n):
        offset = 8*tile
        group = template[:4] if tile in four_row_tiles or tile in horn_tiles else template
        rows.extend(tuple((offset+abs(lit))*(1 if lit > 0 else -1) for lit in row) for row in group)
        if tile in horn_tiles:
            triple = tuple(range(next_site+1, next_site+4))
            next_site += 3
            for port, sign in enumerate((1, -1, 1, -1)):
                rows.append((*[sign*v for v in triple], -(offset+2*port+1), -(offset+2*port+2)))
    for i in range(n):
        sites = [8*((i+shift) % n)+2*port+1 for port, shift in enumerate((0, 1, side, side+1))]
        rows.append((-sites[0], -sites[1], -sites[2], -sites[3], -(sites[3]+1)))
    return rows, next_site


def modal_requests(side, *, head=True, horn_obstructions=True):
    horn_tiles = set(range(0, side**2, 2)) if horn_obstructions else set()
    rows, next_site = tile_body(side, horn_tiles, {1} if head else set())
    if head:
        fixed = [tuple((next_site+abs(lit))*(1 if lit > 0 else -1) for lit in row) for row in physical_six()]
        rows.extend([(-15, *fixed[0][1:]), *fixed[1:]])
    return tuple(rows)


def competing_modes(side):
    """Eight tiles provide one positive cell with four locally less popular options."""
    groups = range(0, 8*(side**2//8), 8)
    horn_tiles = {first+6 for first in groups}
    spare = {first+i for first in groups for i in range(6)}
    rows, next_site = tile_body(side, horn_tiles, spare)
    for first in groups:
        a, b, c, d, e = range(next_site+1, next_site+6)
        next_site += 5
        rows.append((a, b, c, d, e))
        outside = iter(8*tile+2*port+1 for tile in range(first, first+6) for port in range(4))
        for minority in (a, a, b, b, c, c, d, e):
            x, y, z = next(outside), next(outside), next(outside)
            rows.append((-minority, -x, -y, -z, -(z+1)))
    return tuple(rows)
