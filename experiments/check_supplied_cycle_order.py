"""Controls for immutable selector roles, scattered gate hosts and minority exchange."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

from check_three_patch_cycle import asymmetry, covariance
from joined_pairwise_source import bit, grow as mask_grow
from sampler_local_views import mgg_edges
from supplied_cycle_role_order import PIN_DISTANCE, SEED_LIMIT, all_roles, roles_at, shield_constants, supplied_layout
from three_patch_cycle_layout import grow


def split_parts(sites, adjacent):
    left = set(sites)
    parts = []
    while left:
        head = left.pop()
        part, layer = {head}, [head]
        while layer:
            extra = left.intersection(adjacent[layer.pop()])
            left.difference_update(extra)
            part.update(extra)
            layer.extend(extra)
        parts.append(part)
    return parts


def distance_order(adjacent):
    distance = {0: 0}
    todo = deque([0])
    while todo:
        head = todo.popleft()
        for neighbor in adjacent[head]:
            if neighbor not in distance:
                distance[neighbor] = distance[head]+1
                todo.append(neighbor)
    return sorted(distance, key=lambda v: (distance[v], v))


def role_maps(n, adjacent):
    roles = all_roles(n)
    count = len(adjacent)
    yield dict(zip(roles, range(count)))
    rng = Random(7351)
    labels = list(range(count))
    rng.shuffle(labels)
    yield dict(zip(roles, labels))
    yield {role: 3*role[1]+(0 if role[0] == "pin" else 1+role[2]) for role in roles}
    # Place the first two lanes' pin sites toward opposite ends of a distance
    # ordering, then scatter their incident gate roles across the graph.
    labels = distance_order(adjacent)
    left = range(n//32, 3*n//32, 3)
    right = range(5*n//32, 7*n//32, 3)
    slots = {("pin", v): labels[j] for j, v in enumerate(left)}
    slots.update({("pin", v): labels[-j-1] for j, v in enumerate(right)})
    used = set(slots.values())
    remaining = [v for v in labels if v not in used]
    rng.shuffle(remaining)
    stream = iter(remaining)
    for role in roles:
        if role not in slots:
            slots[role] = next(stream)
    yield slots


def physical_orders():
    n = 4096
    side = isqrt(3*n-1)+1
    edges = mgg_edges(side)
    adjacent = [set() for _ in range(side**2)]
    for u, v in edges:
        adjacent[u].add(v)
        adjacent[v].add(u)
    labels = tested = disconnected = max_path = 0
    for index, slots in enumerate(role_maps(n, adjacent)):
        original = dict(slots)
        probe = (13*index) % len(adjacent)
        triples, paths, patches, donors, order = supplied_layout(n, slots, 1, 1, 0, 1, probe)
        assert original == slots and order[-1] == ("probe",)
        assert len(order) == len(set(order)) == 11*n+side**2+2*len(edges)+1
        influence = Counter(site for x in range(n) for site in roles_at(slots, n, x))
        assert max(influence.values()) == 2
        interiors = set().union(*(v for _, v in patches))
        assert triples and probe not in interiors
        all_donors = [x for group in donors for x in group]
        assert len(all_donors) == len(set(all_donors))
        assert all(x >= n//2 and slots["pin", x] not in interiors for x in all_donors)
        previous = {probe}
        for j, (raw, path) in enumerate(zip(triples, paths)):
            a, b, c = raw
            assert a < b < c < n//2 and path[0] == slots["pin", a] and path[-1] == slots["pin", b]
            assert len(path)-1 <= PIN_DISTANCE and all(v in adjacent[u] for u, v in zip(path, path[1:]))
            max_path = max(max_path, len(path)-1)
            for patch, centers in zip(patches[2*j:2*j+2], ((a, b), (c,))):
                seed, inside = patch
                assert all(roles_at(slots, n, x) <= seed for x in centers)
                assert inside == seed and grow(seed, adjacent, 2).isdisjoint(previous)
                previous.update(seed)
                disconnected += int(len(split_parts(seed, adjacent)) > 1)
        labels += len(order)
        tested += len(triples)
    return labels, tested, disconnected, max_path


ARMS = (0b000000111, 1 << 4, 1 << 6, 1 << 8)
INTERIOR = sum(ARMS)
OUTSIDE = 511 ^ INTERIOR
PATH = [((1 << (i+1)) | ((1 << i) >> 1)) & 511 for i in range(9)]


def table(zeros, q):
    walls = sum(bit(zeros, i) != bit(zeros, i+1) for i in range(8))
    common = q**(2*(8-walls))
    for i in range(9):
        if bit(INTERIOR, i):
            common *= q+1 if bit(zeros, i) else 2*q
    row = []
    for raw in range(8):
        w = common
        for j, (pin, gate) in enumerate(((0, 4), (2, 1), (6, 8))):
            one = bit(raw, j)
            w *= 1 if one and bit(zeros, pin) else q
            w *= q*q+1 if one or bit(zeros, gate) else 2*q
        row.append(w)
    return tuple(row)


def separated_exchange(q):
    rows = {z: table(z, q) for z in range(512)}
    wired = {z: row for z, row in rows.items() if not z & OUTSIDE}
    wired_triple = [sum(row[x] for row in wired.values()) for x in range(8)]
    assert covariance(wired_triple, 0, 1) > 0 and covariance(wired_triple, 0, 2) == 0
    # A remote gate host differs between replicas, while the pin-path
    # selectors are equal. Swapping just that path and the raws changes mass.
    mismatch = F(rows[1 << 4][6]*wired[0][7], rows[1 << 4][7]*wired[0][6])
    assert mismatch == F(q*q+1, 2*q)
    verified, weights, error = 0, [], []
    for future in range(2):
        fixed = 1+future
        physical = {}
        for s, row in rows.items():
            if s.bit_count()+fixed < 9:
                external = (19 if bit(s, 3) != bit(s, 7) else 1)*(2+future*(1+bit(s, 5)))
                physical[s] = tuple(v*external for v in row)
        weights.append([sum(row[x] for row in physical.values()) for x in range(8)])
        bad = 0
        for s, row in physical.items():
            for z, other in wired.items():
                grown = [mask_grow(arm, arm | s | z, PATH) for arm in ARMS]
                if any(g & OUTSIDE for g in grown) or fixed+(s & OUTSIDE).bit_count()+6 >= 9:
                    bad += sum(row)*sum(other)
                    continue
                region = 0
                for g in grown:
                    region |= g
                flips = region & (s ^ z)
                new, second = physical[s ^ flips], wired[z ^ flips]
                for x in range(8):
                    assert row[x]*other[0] == new[0]*second[x]
                    assert row[0]*other[x] == new[x]*second[0]
                verified += 64
        error.append(bad)
    for prefix in ((0,), (1,), (0, 1)):
        row = [sum(weights[f][x] for f in prefix) for x in range(8)]
        scale = sum(row)*sum(wired_triple)
        tv = F(sum(abs(a*sum(wired_triple)-b*sum(row)) for a, b in zip(row, wired_triple)), 2*scale)
        assert tv <= F(sum(error[f] for f in prefix), scale)
        assert abs(asymmetry(row)-asymmetry(wired_triple)) <= 6*tv
    return verified, mismatch


def punctured_bounds():
    assert 21**128 > 512*20**128
    n = 2**25
    blocked = F(n, 20480)
    size = F(n, 512)
    for _ in range(128):
        size = F(21, 20)*size-blocked
    assert size > n//2
    radius, length = shield_constants(2000000, 16)
    lower = (2000000+1278)//1279
    q = 2000000//2560-1
    g = (2*(PIN_DISTANCE+2)+1)*(1+(lower+2)*(8*16+6))+1
    assert 1+q*SEED_LIMIT-(q-8)*(radius+1)+(2*SEED_LIMIT).bit_length() < -g-10
    assert length > g+17
    return radius, length


if __name__ == "__main__":
    labels, triples, islands, distance = physical_orders()
    print(f"Kept 12,288 roles per supplied allocation and checked {labels:,} private labels, "
          f"{triples} triples and {islands} disconnected seeds. Maximum tested pin distance {distance}.")
    rows = [separated_exchange(q) for q in (2, 3, 7)]
    print(f"Verified {sum(v[0] for v in rows):,} multi-component swap identities. "
          f"Omitting the remote gate gives mass ratio {rows[1][1]} at reciprocal penalty three.")
    print("Integer shielding radius and run bound at a=2000000, J=16:", punctured_bounds())
