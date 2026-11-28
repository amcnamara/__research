"""Positive expansion separating the control-independent weight of an isolated spacer."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

from known_parent_xor_gas import COLORS, endpoint_sum
from physical_xor_parent_law import open_factor


@cache
def left_distribution(control, probe):
    weights = [endpoint_sum(control, probe, u, None) for u in COLORS]
    return tuple(F(w, sum(weights)) for w in weights)


@cache
def isolated(probe, next_probe, shift, control, next_control):
    left = left_distribution(control, probe)
    right = left_distribution(next_control, next_probe)
    return sum(left[u]*right[v]*open_factor(control, u, v, shift)
               for u, v in product(COLORS, repeat=2))


@cache
def blind_weight(probe, next_probe, shift):
    return min(isolated(probe, next_probe, shift, c, d) for c, d in product(range(2), repeat=2))


def ring_runs(length, opened):
    """List the oriented maximal runs, choosing origin zero on the complete ring."""
    if len(opened) == length:
        return [tuple(range(length))]
    runs = []
    for start in sorted(j for j in opened if (j-1) % length not in opened):
        seq = []
        j = start
        while j in opened:
            seq.append(j)
            j = (j+1) % length
        runs.append(tuple(seq))
    return runs


def tile_shapes(length, opened):
    """Length-one entries allow either singleton type. Other entries are unique."""
    result = []
    for run in ring_runs(length, opened):
        if len(run) == 1:
            result.append((run[0], 1))
            continue
        even_prefix = len(run)-3 if len(run) % 2 else len(run)
        result.extend((run[j], 2) for j in range(0, even_prefix, 2))
        if even_prefix != len(run):
            result.append((run[even_prefix], 3))
    return result


def covered(length, tile):
    start, kind = tile
    return tuple((start+j) % length for j in range(max(1, kind)))


def valid_tiles(length, tiles):
    hits = [j for tile in tiles for j in covered(length, tile)]
    return (len(set(hits)) == len(hits) and
            {(start, max(1, kind)) for start, kind in tiles} == set(tile_shapes(length, set(hits))))


def run_probability(length, run, controls, probes, demand):
    """Marginal over independent left colors by a three-state transfer."""
    start = run[0]
    law = left_distribution(controls[start], probes[start])
    closed = len(run) == length
    result = F(0)
    for first, mass in enumerate(law):
        row = [mass if u == first else F(0) for u in COLORS]
        for j in run:
            k = (j+1) % length
            right = left_distribution(controls[k], probes[k])
            row = [sum(row[u]*open_factor(controls[j], u, v, j == demand) for u in COLORS) *
                   (int(v == first) if closed and k == start else right[v]) for v in COLORS]
        result += sum(row)
    return result


def color_factor(length, tiles, controls, probes, demand):
    """Omit the spacer powers. Kind zero is blind and kind one is its residual."""
    result = F(1)
    consecutive = set()
    for j, kind in tiles:
        if kind >= 2:
            consecutive.update(covered(length, (j, kind)))
        else:
            k = (j+1) % length
            floor = blind_weight(probes[j], probes[k], j == demand)
            result *= (isolated(probes[j], probes[k], j == demand, controls[j], controls[k])-floor
                       if kind else floor)
    return result*prod(run_probability(length, run, controls, probes, demand)
                       for run in ring_runs(length, consecutive))


def physical_rate_bound(coupling):
    """Worst expanded neighborhood for eight shifted triples of at most 49 old rows."""
    if coupling < 3:
        raise ValueError("the registered selector side forces J >= 3")
    zones = 14*(8*49 + 4)
    denominator = F(63, 8)*coupling + F(9, 2)
    a_theta = 1/(102400*denominator)
    selector = F(3*1204+120*zones, 2**96)
    spacer = (3*(8072+max(2016, 32*coupling+1010+F(2, 96)))+1008*zones)*a_theta/31
    return selector+spacer+32*a_theta/96+F(10, 2**700)
