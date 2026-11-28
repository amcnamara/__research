"""Construct the physical order while retaining every supplied selector role."""

from collections import deque
from math import isqrt

from sampler_local_views import mgg_edges
from three_patch_cycle_layout import buffered_order, grow


PIN_DISTANCE = 256
SEED_LIMIT = PIN_DISTANCE+9


def shield_constants(repeat, coupling):
    lower_bits = (repeat+1278)//1279
    q_bits = repeat//2560-1
    if q_bits <= 8:
        raise ValueError("the body repetition does not meet the original penalty bound")
    floor_bits = 1+(lower_bits+2)*(8*coupling+6)
    gap_bits = (2*(PIN_DISTANCE+2)+1)*floor_bits+1
    charges = (2*SEED_LIMIT).bit_length()
    radius = max(SEED_LIMIT, 1+(gap_bits+SEED_LIMIT*q_bits+charges+12)//(q_bits-8))
    max_vertices = SEED_LIMIT*(8**(radius+1)-1)//7
    max_edges = repeat*(7+16*coupling)*max_vertices
    length = gap_bits+(max_edges+1).bit_length()+17
    return radius, length


def all_roles(n):
    return ([("pin", x) for x in range(n)]
            + [("gate", x, d) for x in range(n) for d in range(2)])


def roles_at(slots, n, x):
    return {slots["pin", x], *(slots["gate", y, d] for y in (x, (x+1) % n) for d in range(2))}


def pin_path(adjacent, blocked, first, second):
    """Return the least breadth-first contact between two lists of pin sites."""
    parents = {p: None for p in first}
    layer = deque(first)
    for _ in range(PIN_DISTANCE+1):
        following = deque()
        while layer:
            p = layer.popleft()
            if p in second:
                route = [p]
                while parents[p] is not None:
                    p = parents[p]
                    route.append(p)
                return tuple(reversed(route))
            for neighbor in adjacent[p]:
                if neighbor not in parents and neighbor not in blocked:
                    parents[neighbor] = p
                    following.append(neighbor)
        layer = following
        if not layer:
            break
    return ()


def supplied_layout(n, slots, repeat, coupling, radius, buffer, probe=0):
    side = isqrt(3*n-1)+1
    count = side**2
    roles = all_roles(n)
    if set(slots) != set(roles) or len(set(slots.values())) != len(roles):
        raise ValueError("the pin and clause roles need distinct supplied slots")
    if not all(0 <= v < count for v in slots.values()) or not 0 <= probe < count:
        raise ValueError("selector index outside the square")
    edges = mgg_edges(side)
    graph = [set() for _ in range(count)]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    adjacent = tuple(tuple(sorted(row)) for row in graph)
    lanes = [tuple(range(i*n//32, (i+2)*n//32, 3)) for i in (1, 5, 9)]
    hosts = {x: roles_at(slots, n, x) for lane in lanes for x in lane}
    donor_lane = range(n//2, n)
    per_run = (buffer+repeat-1)//repeat
    clearance = 2*radius+2
    blocked = grow({probe}, adjacent, clearance)
    triples, patches, reservations, paths = [], [], [], []
    all_interiors = set()
    while True:
        sources = [{slots["pin", x]: x for x in lane if hosts[x].isdisjoint(blocked)}
                   for lane in lanes[:2]]
        route = pin_path(adjacent, blocked, *sources)
        if not route:
            break
        x, y = sources[0][route[0]], sources[1][route[-1]]
        pair = set(route) | hosts[x] | hosts[y]
        joined_clear = grow(pair, adjacent, clearance)
        z = next((z for z in lanes[2] if hosts[z].isdisjoint(blocked)
                  and hosts[z].isdisjoint(joined_clear)), None)
        if z is None:
            break
        single = hosts[z]
        extra = [(s, grow(s, adjacent, radius)) for s in (pair, single)]
        occupied = all_interiors.union(*(v for _, v in extra))
        required = [(repeat*(7+16*coupling)*len(v)+1)*per_run for _, v in extra]
        supply = sum(slots["pin", j] not in occupied for j in donor_lane)
        if supply < sum(reservations)+sum(required):
            break
        triples.append((x, y, z))
        paths.append(route)
        patches.extend(extra)
        reservations.extend(required)
        all_interiors = occupied
        blocked.update(joined_clear)
        blocked.update(grow(single, adjacent, clearance))

    safe_donors = iter(j for j in donor_lane if slots["pin", j] not in all_interiors)
    donors = [tuple(next(safe_donors) for _ in range(number)) for number in reservations]
    regions = {v: i for i, (_, sites) in enumerate(patches) for v in sites}
    order = buffered_order(roles, edges, count, slots, regions, donors, repeat, coupling, per_run)
    return triples, paths, patches, donors, order
