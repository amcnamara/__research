"""Deterministic labeled equality-cycle order with paired and single selector patches."""

from collections import deque
from itertools import chain
from math import isqrt

from sampler_local_views import mgg_edges


def certified_sizes(repeat, coupling):
    # The literal body penalty is (2559/2560)^repeat. Work with integer
    # exponents so even the very small covariance bound needs no long fraction.
    penalty_bits = (repeat+1278)//1279
    zero_bits = repeat//2560-1
    if zero_bits <= 8:
        raise ValueError("the body repetition does not meet the original penalty bound")
    floor_bits = 1+(penalty_bits+2)*(8*coupling+6)
    gap_bits = 7*floor_bits+1
    radius = max(12, (gap_bits+12*zero_bits+12)//(zero_bits-8)+1)
    edge_cap = maximum_edges(radius, repeat, coupling)
    buffer = gap_bits+(edge_cap+1).bit_length()+17
    return radius, buffer


def maximum_edges(radius, repeat, coupling):
    return repeat*(7+16*coupling)*12*(8**(radius+1)-1)//7


def grow(start, adjacent, distance):
    found, layer = set(start), set(start)
    for _ in range(distance):
        layer = {j for i in layer for j in adjacent[i]}-found
        if not layer:
            break
        found.update(layer)
    return found


def selector_patches(adjacent, count, radius):
    regions, occupied = [], {0}
    for root in range(1, len(adjacent)):
        if len(regions) == count:
            break
        if root in occupied:
            continue
        seed, seen, todo = [root], {root}, deque([root])
        while todo and len(seed) < 12:
            for neighbor in adjacent[todo.popleft()]:
                if neighbor not in seen:
                    seen.add(neighbor)
                    seed.append(neighbor)
                    todo.append(neighbor)
                    if len(seed) == 12:
                        break
        if len(seed) < 12:
            continue
        interior = grow(seed, adjacent, radius)
        collar = grow(interior, adjacent, 1)
        if collar.isdisjoint(occupied):
            regions.append((seed, interior))
            occupied.update(collar)
    return regions[:2*(len(regions)//2)]


def cycle_layout(n, repeat, coupling, radius, buffer):
    side = isqrt(3*n-1)+1
    count = side**2
    edges = mgg_edges(side)
    adjacency = [set() for _ in range(count)]
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    ordered = [tuple(sorted(row)) for row in adjacency]
    edge_cap = maximum_edges(radius, repeat, coupling)
    donors_per_run = (buffer+repeat-1)//repeat
    donor_cap = (edge_cap+1)*donors_per_run
    request = min(n//192, (n//2)//(2*donor_cap))
    patches = selector_patches(ordered, 2*request, radius)
    triples = [tuple(t*n//32+3*j for t in (1, 5, 9)) for j in range(len(patches)//2)]
    region = {v: j for j, (_, sites) in enumerate(patches) for v in sites}
    roles = [("pin", v) for v in range(n)]
    roles.extend(("gate", v, s) for v in range(n) for s in range(2))
    slots = {}
    for j, triple in enumerate(triples):
        for patch_index, centers in ((2*j, triple[:2]), (2*j+1, triple[2:])):
            seed = iter(patches[patch_index][0])
            for center in centers:
                slots["pin", center] = next(seed)
            for center in centers:
                for end in (center, (center+1) % n):
                    for direction in range(2):
                        slots["gate", end, direction] = next(seed)
    outside = (v for v in range(count) if v not in region and v != 0)
    donors = [range(n//2+j*donor_cap, n//2+(j+1)*donor_cap) for j in range(len(patches))]
    for v in chain.from_iterable(donors):
        slots["pin", v] = next(outside)
    occupied = set(slots.values())
    available = (v for v in range(count) if v not in occupied)
    for role in roles:
        if role not in slots:
            slots[role] = next(available)

    order = buffered_order(roles, edges, count, slots, region, donors, repeat, coupling, donors_per_run)
    return slots, triples, patches, donors, order


def buffered_order(roles, edges, count, slots, region, donors, repeat, coupling, donors_per_run):
    """Emit original labels in the patch lists, donor runs and final remainder."""
    local = [[] for _ in donors]
    remaining = []

    def place(keys, hosts):
        locations = {region[h] for h in hosts if h in region}
        assert len(locations) <= 1
        destination = local[locations.pop()] if locations else remaining
        destination.extend(keys)

    for role in roles:
        if role[0] == "pin":
            labels = [role+(j,) for j in range(repeat)]
        else:
            labels = [role+(row, j) for row in range(5) for j in range(repeat)]
        place(labels, [slots[role]])
    for i in range(count):
        place([("reward", i, j) for j in range(repeat)], [i])
    for i, edge in enumerate(edges):
        place([("eq", i, s, j) for s in range(2) for j in range(repeat*coupling)], edge)

    order, used = [], set()
    for labels, reserved in zip(local, donors):
        assert (len(labels)+1)*donors_per_run <= len(reserved)
        stream = iter(reserved)
        for pos in range(len(labels)+1):
            for _ in range(donors_per_run):
                v = next(stream)
                used.add(v)
                order.extend(("pin", v, j) for j in range(repeat))
            if pos < len(labels):
                order.append(labels[pos])
    order.extend(e for e in remaining if e[0] != "pin" or e[1] not in used)
    order.append(("probe",))
    return order
