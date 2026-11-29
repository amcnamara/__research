"""Exact joint draws and finite-activity prices on plane cycles and joined triangles."""

from fractions import Fraction as F
from functools import cache
from math import comb, prod

from perfect_fano_winding import exact_choice
from plane_four_switch_regular_completions import PlaneCompletions
from sparse_signed_clauses_for_regular_completion_loss import SwitchWireColors, native_activities
from winding_at_signed_five_row_junctions import complete_source_word


def plane_cycle(m):
    if m < 3:
        raise ValueError("expected a simple cycle with at least three vertices")
    return PlaneCompletions([((2*i-1) % (2*m), 2*i) for i in range(m)])


def plane_petals(count):
    if count < 1:
        raise ValueError("expected at least one triangular petal")
    hub, outer = [], []
    for i in range(count):
        d = 6*i
        hub.extend((d, d+5))
        outer.extend(((d+1, d+2), (d+3, d+4)))
    return PlaneCompletions([hub, *outer])


def cycle_partition(m, y):
    """The full raw partition normalized only by the physical private factors."""
    trace, det = 4*(1+y*y), 3*(1-y*y)**2
    old, current = 2, trace
    for _ in range(1, m):
        old, current = current, trace*current-det*old
    return current + 2*(1-y*y)**m


def cycle_messages(m, r, marker=1):
    z = r*r
    transfer = ((1+marker, z), (1, (1+marker)*z))
    powers = [((1, 0), (0, 1))]
    for _ in range(m):
        previous = powers[-1]
        powers.append(tuple(tuple(sum(transfer[a][b]*previous[b][c] for b in (0, 1))
                                  for c in (0, 1)) for a in (0, 1)))
    return transfer, powers


def cycle_modes(m, y, rng, *, fair=None):
    """Return a mode mask, sharing the equal-spin coins with a supplied uniform mask."""
    if not 0 <= y <= 1:
        raise ValueError("activity outside the ferromagnetic range")
    r = (1-F(y))/(1+F(y))
    transfer, powers = cycle_messages(m, r)
    whole = (1 << m)-1
    weights = (powers[m][0][0], powers[m][1][1], 2*r**m)
    first = exact_choice((0, 1, 2), weights, rng)
    if first == 2:
        return whole
    spins = [first]
    for i in range(1, m):
        weights = [transfer[spins[-1]][b]*powers[m-i][b][first] for b in (0, 1)]
        spins.append(exact_choice((0, 1), weights, rng))
    fair = rng.randrange(1 << m) if fair is None else fair
    for i, (a, b) in enumerate(zip(spins, spins[1:]+spins[:1])):
        if a != b:
            fair &= ~(1 << i)
    return fair


def limited_ground_modes(m, rng):
    """Edit at most floor(m/6) fair bits, with bounded ground likelihood ratio."""
    mask = rng.randrange(1 << m)
    blocks = m//6
    if blocks and rng.randrange(2):
        ones = [i for i in range(6*blocks) if mask >> i & 1]
        for i in rng.sample(ones, min(blocks, len(ones))):
            mask ^= 1 << i
    return mask


@cache
def edited_masses(m):
    """Mass per individual proposed mask, indexed by weight in the first 6 floor(m/6) bits."""
    moves, tail = divmod(m, 6)
    n = 6*moves
    masses = []
    for j in range(n+1):
        unshifted = comb(n, j)
        if j == 0:
            shifted = sum(comb(n, i) for i in range(moves+1))
        else:
            shifted = comb(n, j+moves) if j+moves <= n else 0
        masses.append(F(unshifted+shifted, (1 << (n+1+tail))*unshifted))
    return tuple(masses)


def ground_mass(m, weight):
    return F((1 << (m-weight)) + 3*(weight == m), 3**m+3)


@cache
def rejection_bound(m):
    n = m-m%6
    return max(ground_mass(m,j+k)/q for j,q in enumerate(edited_masses(m)) for k in range(m-n+1))


def exact_edited_ground(m, rng):
    bound = rejection_bound(m)
    prefix = (1 << (m-m%6))-1
    while True:
        mask = limited_ground_modes(m,rng)
        q = edited_masses(m)[(mask & prefix).bit_count()]
        accept = ground_mass(m,mask.bit_count())/(q*bound)
        if rng.randrange(accept.denominator) < accept.numerator:
            return mask


@cache
def triangle_rings():
    graph = plane_petals(1)
    result = []
    for mask in range(8):
        rings = graph.rings(mask)
        seam, = (len(c)//4 for c in rings if 0 in c)
        others = tuple(len(c)//4 for c in rings if 0 not in c)
        result.append((seam, others))
    return tuple(result)


def petal_weights(y):
    result = []
    for sign in (1, -1):
        weights = []
        for seam, others in triangle_rings():
            weights.append((1+sign*y)**seam * prod((1+y)**l + (1-y)**l for l in others))
        result.append(weights)
    return result


def petal_partition(count, y):
    return sum(sum(weights)**count for weights in petal_weights(y))


def petal_modes(count, y, rng):
    weights = petal_weights(y)
    selected = exact_choice(weights, [sum(row)**count for row in weights], rng)
    return sum(exact_choice(range(8), selected, rng) << (3*i) for i in range(count))


def full_native(graph, mask, t, copies, rng, *, anchor=None):
    if type(copies) is not int or copies < 1:
        raise ValueError("positive copy count required")
    wires = SwitchWireColors(graph)
    a, _ = native_activities(True, t)
    raw = wires.color_word(graph.settings(mask), activity=a**copies, rng=rng)
    return complete_source_word(wires.rows*copies, True, t, raw, rng, anchor=anchor)
