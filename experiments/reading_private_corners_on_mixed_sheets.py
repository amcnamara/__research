"""Read private OR corners on demand after sampling the common native core."""

from fractions import Fraction as Q
from math import comb

from cold_samples_on_mixed_warm_stars import COLD
from passive_packet_perfect_sample import coin, weighted_index

P_FALSE = COLD / (3 + COLD)


def binomial(n, p):
    return tuple(comb(n, k) * p**k * (1-p)**(n-k) for k in range(n+1))


def shell_bounds(active, unread, p=P_FALSE):
    """Optimal moment lower bound and the exact moment of the uniform shift mixture."""
    if not 0 <= unread <= active or not 0 < p < Q(1, 4):
        raise ValueError("invalid shell parameters")
    read = active - unread
    target = binomial(active, p)
    residual = binomial(unread, Q(1, 4))
    cumulative = [Q(0)]
    for mass in residual:
        cumulative.append(cumulative[-1] + mass)
    mode = (unread+1)//4
    lower = upper = Q(0)
    law = []
    for k, mass in enumerate(target):
        lo, hi = max(0, k-read), min(k, unread)
        best = residual[min(hi, max(lo, mode))]
        mixed = (cumulative[hi+1]-cumulative[lo]) / (read+1)
        lower += mass**2 / best
        upper += mass**2 / mixed
        law.append(mixed)
    return lower, upper, tuple(law)


def different_corner(corner, rng):
    number = rng.randrange(3)
    return number + (number >= corner)


def complete_with_reads(sheet, core, read_corner, rng, *, unread_fraction=None):
    """Return a complete native word and number of indexed sign reads.

    Only read_corner(host) provides the forbidden two-end corner of an ordinary
    private row. The public sheet may give every such corner the value zero.
    None uses the exact optimal-mean rule. A fraction uses the capped proposal.
    """
    if any(len(choices) != 4 for choices in sheet.options):
        raise ValueError("this completion uses free private leaves")
    bits = {v: (core >> j) & 1 for j, v in enumerate(sheet.names)}
    exposed = [leaf.host for leaf in sheet.ordinary_leaves if bits[leaf.host] == leaf.sign]
    forced_bad = set()
    if unread_fraction is None:
        selected = {host for host in exposed if not coin(4*P_FALSE, rng)}
    else:
        if not 0 <= unread_fraction <= 1:
            raise ValueError("unread fraction must lie in [0,1]")
        keep = len(exposed) - int(unread_fraction * len(exposed))
        order = rng.sample(exposed, keep)
        selected = set(order)
        forced_bad = set(order[:rng.randrange(keep+1)])

    for leaf in sheet.leaves:
        if leaf.xor:
            probabilities = [COLD ** leaf.cost(bits[leaf.host], y) for y in range(4)]
            pair = weighted_index(probabilities, rng)
        elif leaf.host in selected:
            corner = read_corner(leaf.host)
            if corner not in range(4):
                raise ValueError("a private clause needs its two-bit corner")
            pair = corner if leaf.host in forced_bad else different_corner(corner, rng)
        else:
            pair = rng.randrange(4)
        for j, v in enumerate(leaf.ends):
            bits[v] = (pair >> j) & 1
    return tuple(bits[v] for v in sheet.all_names), len(selected)


def draw_with_reads(chart, read_corner, rng, *, unread_fraction=None):
    return complete_with_reads(chart.sheet, chart.draw_core(rng), read_corner, rng,
                               unread_fraction=unread_fraction)
