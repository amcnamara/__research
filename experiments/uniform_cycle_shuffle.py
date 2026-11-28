"""Test for scattered true-pin buffers in a given or uniformly shuffled cycle order."""

from fractions import Fraction
from math import comb, isqrt, perm
from random import SystemRandom

from sampler_local_views import mgg_edges
from supplied_cycle_role_order import shield_constants, supplied_layout


def patch_probability(size, focal_count, donor_bits, copies, width):
    if min(focal_count, copies, width) < 1 or donor_bits < 0 or donor_bits*copies+focal_count > size:
        raise ValueError("focal and donor labels must fit in the body permutation")
    neighbors = 2*width*focal_count
    if size-neighbors < focal_count or donor_bits < neighbors:
        return Fraction(0)
    separated = Fraction(comb(size-neighbors, focal_count), comb(size, focal_count))
    donor_fraction = Fraction(perm(donor_bits, neighbors)*copies**neighbors,
                              perm(size-focal_count, neighbors))
    return separated*donor_fraction


def successful_tests(order, focal, donors, width):
    """Return the used raw donor bits of each test having disjoint safe windows."""
    position = {label: i for i, label in enumerate(order)}
    successful = {}
    for test, labels in enumerate(focal):
        centers = sorted(position[label] for label in labels)
        if not centers or centers[0] < width or centers[-1]+width >= len(order):
            continue
        if any(b-a <= 2*width for a, b in zip(centers, centers[1:])):
            continue
        used = []
        for center in centers:
            nearby = order[center-width:center]+order[center+1:center+1+width]
            if any(label not in donors for label in nearby):
                break
            used.extend(donors[label] for label in nearby)
        else:
            if len(set(used)) == len(used):
                successful[test] = frozenset(used)
    return successful


def independent_donors(successful):
    chosen, used = [], set()
    for test, bits in successful.items():
        if used.isdisjoint(bits):
            chosen.append(test)
            used.update(bits)
    return chosen


def cycle_certificate(n, slots, repeat, coupling, shuffled=None, rng=None, probe=0,
                      radius=None, width=None):
    if radius is None or width is None:
        default_radius, base_width = shield_constants(repeat, coupling)
        radius = default_radius if radius is None else radius
        width = base_width+1 if width is None else width
    triples, _, patches, _, template = supplied_layout(n, slots, repeat, coupling, radius, width, probe)
    body = template[:-1]
    if shuffled is None:
        rng = SystemRandom() if rng is None else rng
        rng.shuffle(body)
    else:
        if len(shuffled) != len(template) or shuffled[-1] != ("probe",) or set(shuffled) != set(template):
            raise ValueError("the supplied order must permute the labeled body and leave the probe last")
        body = list(shuffled[:-1])
    # Keep a positive linear donor pool in the last half. Every triple left
    # after truncating the packing retains its complete selector neighborhoods.
    donor_lane = range(n//2, n)
    lost = set()
    admitted = 0
    for j in range(len(triples)):
        candidate = lost.union(patches[2*j][1], patches[2*j+1][1])
        if 4*sum(slots["pin", v] not in candidate for v in donor_lane) < n:
            break
        lost = candidate
        admitted += 1
    region = {v: j//2 for j, (_, sites) in enumerate(patches[:2*admitted]) for v in sites}
    donors = {("pin", v, i): v for v in donor_lane if slots["pin", v] not in region
              for i in range(repeat)}
    selector_edges = mgg_edges(isqrt(3*n-1)+1)
    focal = [[] for _ in range(admitted)]
    for label in body:
        if label[0] == "eq":
            hosts = selector_edges[label[1]]
        elif label[0] == "reward":
            hosts = (label[1],)
        else:
            hosts = (slots[label[:-1] if label[0] == "pin" else label[:3]],)
        assigned = {region[v] for v in hosts if v in region}
        if assigned:
            assert len(assigned) == 1
            focal[assigned.pop()].append(label)
    successful = successful_tests(body, focal, donors, width)
    retained = independent_donors(successful)
    return body+[("probe",)], [triples[j] for j in retained], successful, tuple(map(len, focal)), len(donors)//repeat
