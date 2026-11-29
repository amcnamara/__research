"""A regular lift with a detectable color in the vote-relative 000 clause-pair graph."""

from collections import Counter
from itertools import product

from signed_literal_votes_on_matching_error_sources import balanced_layer_corner, switched_corners


def layer_schedule():
    """Nine standard 64-layer packets realize all rational subdivision frequencies."""
    used = Counter()
    for _ in range(9):
        for layer in range(64):
            p = int(layer >= 33)
            h = balanced_layer_corner(p, layer - 33 if p else layer)
            mass = 7 + (h != 0) + (h == 7)
            tied = 21 * (3 - h.bit_count())
            parity_end = tied + 2 * (9*mass - tied)//3
            j = used[h]
            kind = "equal" if j < tied else "parity" if j < parity_end else "uniform"
            used[h] += 1
            yield h, p, kind


def color_rows(p, kind):
    for t, z in product(range(8), repeat=2):
        if t.bit_count() % 2 != p:
            continue
        if kind == "equal" and z not in (0, 7):
            continue
        if kind == "parity" and z.bit_count() % 2 != p:
            continue
        yield t, z, {"equal": 12, "parity": 6, "uniform": 3}[kind]


def printed_lift(copies, rng):
    """Two signings with the same scopes, switch and full matching of parity errors."""
    table, masks, marked = [], [], []
    chosen = set()
    for h, p, kind in layer_schedule():
        for t, z, repeat in color_rows(p, kind):
            for _ in range(repeat):
                # Both introduced and removed 000 triangles occur in the balanced fixture.
                hit = (kind == "equal" and (t, h) in ((3, 1), (4, 0)) and
                       (t, z) not in chosen)
                if hit:
                    chosen.add((t, z))
                columns = []
                for j in range(3):
                    label = 2*((t >> j) & 1) + ((z >> j) & 1)
                    column = list(range(1+(4*j+label)*copies, 1+(4*j+label+1)*copies))
                    rng.shuffle(column)
                    columns.append(column)
                for row in zip(*columns):
                    if hit:
                        marked.append(len(table))
                    table.append((row, t, False))
                    masks.append(h)
    assert len(marked) == 4*copies
    switch = rng.getrandbits(12*copies)
    for selected in (None, masks):
        rows = list(switched_corners(table, marked, switch, rng, relative_masks=selected))
        for index in marked:
            scope = table[index][0]
            rows[index] = tuple(-v if ((3 >> j) ^ (switch >> (v-1))) & 1 else v
                                for j, v in enumerate(scope))
        yield rows, switch, marked
