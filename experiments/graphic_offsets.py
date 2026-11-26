"""Finite checks of the signed owner digraph and its graphic affine interpretation."""

from itertools import product
from random import Random


def rank(vectors):
    basis = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
    return len(basis)


def relative_colors(sites, colors):
    word = 0
    position = 0
    for owner, *neighbors in sites:
        for neighbor in neighbors:
            word |= (((colors >> owner) ^ (colors >> neighbor)) & 1) << position
            position += 1
    return word


def site_masks(sites):
    position = 0
    masks = []
    for site in sites:
        width = len(site) - 1
        masks.append(((1 << width) - 1) << position)
        position += width
    return masks


def directed_data(n, sites):
    outgoing = [[] for _ in range(n)]
    position = 0
    for owner, *neighbors in sites:
        for neighbor in neighbors:
            outgoing[owner].append((neighbor, position))
            position += 1

    cycles = []
    for start in range(n):
        def visit(vertex, seen, path, used):
            for target, index in outgoing[vertex]:
                edge = (vertex, target, index)
                if target == start:
                    cycles.append((path + [edge], used | (1 << index)))
                elif target > start and target not in seen:
                    visit(target, seen | {target}, path + [edge], used | (1 << index))
        visit(start, {start}, [], 0)
    return outgoing, cycles


def construct(outgoing, cycles, forbidden):
    # The labels are the complements of the packed forbidden differences.
    desired = ~forbidden
    known = {v: 0 for v, arcs in enumerate(outgoing) if not arcs}

    def extend():
        while True:
            previous = len(known)
            for v, arcs in enumerate(outgoing):
                if v not in known:
                    for target, j in arcs:
                        if target in known:
                            known[v] = known[target] ^ ((desired >> j) & 1)
                            break
            if len(known) == previous:
                return

    extend()
    for edges, mask in cycles:
        if edges[0][0] in known or (desired & mask).bit_count() % 2:
            continue
        known[edges[0][0]] = 0
        for v, target, j in edges:
            known[target] = known[v] ^ ((desired >> j) & 1)
        extend()
    if len(known) == len(outgoing):
        return sum(value << v for v, value in known.items())
    return None


def check_random():
    rng = Random(740103)
    rejected = 0
    for _ in range(650):
        n = rng.randrange(2, 9)
        owners = rng.sample(range(n), rng.randrange(1, n + 1))
        sites = []
        for owner in owners:
            candidates = [v for v in range(n) if v != owner]
            neighbors = rng.sample(candidates, rng.randint(1, min(len(candidates), 4)))
            sites.append([owner] + neighbors)
        masks = site_masks(sites)
        forbidden = rng.getrandbits(sum(len(s) - 1 for s in sites))
        outgoing, cycles = directed_data(n, sites)
        witness = construct(outgoing, cycles, forbidden)
        def valid(x):
            differences = relative_colors(sites, x) ^ forbidden
            return all(differences & mask for mask in masks)
        yes = any(valid(x) for x in range(1 << (n - 1)))
        assert (witness is not None) == yes
        assert witness is None or valid(witness)
        rejected += not yes
    return rejected


def check_core(sites, expected_rank):
    n = len(sites)
    normals = [[(1 << s[0]) ^ (1 << v) for v in s[1:]] for s in sites]
    alternating = [0] * n
    for i, j, k in sites:
        for a, b in ((i, j), (j, k), (k, i)):
            alternating[a] ^= 1 << b
            alternating[b] ^= 1 << a
    assert rank(alternating) == expected_rank
    for family in range(1, 1 << n):
        size = family.bit_count()
        r = rank(vec for i, block in enumerate(normals) if (family >> i) & 1 for vec in block)
        if size >= n - 1:
            assert r == n - 1
        else:
            assert r >= size + 1


def check_fano():
    n = 7
    sites = [(i, (i + 1) % n, (i + 3) % n) for i in range(n)]
    check_core(sites, 6)
    masks = site_masks(sites)
    shifts = {relative_colors(sites, x) for x in range(1 << n)}
    full = {sum(value << (2 * i) for i, value in enumerate(values))
            for values in product((1, 2, 3), repeat=n)}
    direct_accepted = {shift ^ word for shift in shifts for word in full}
    outgoing, cycles = directed_data(n, sites)
    all_bits = (1 << (2 * n)) - 1
    direct_bad = set(range(all_bits + 1)) - direct_accepted
    assert len(shifts) == 64 and direct_bad == shifts
    signed_bad = {b for b in range(all_bits + 1)
                  if all(((b ^ all_bits) & mask).bit_count() % 2 for _, mask in cycles)}
    assert signed_bad == direct_bad
    for b in range(0, all_bits + 1, 23):
        x = construct(outgoing, cycles, b)
        assert (x is None) == (b in direct_bad)
        assert x is None or all((relative_colors(sites, x) ^ b) & mask for mask in masks)
    deletion_counts = []
    words = [relative_colors(sites, x) for x in range(1 << n)]
    for i in range(n):
        deleted = {x for x, w in enumerate(words) if all(w & m for j, m in enumerate(masks) if j != i)}
        for value in (1, 2, 3):
            repaired = {x for x, w in enumerate(words) if all((w ^ (value << (2 * i))) & m for m in masks)}
            assert deleted == repaired
        deletion_counts.append(len(deleted))
    return len(cycles), deletion_counts


if __name__ == '__main__':
    print("650 signed owner systems including", check_random(), "rejections")
    cycle_count, counts = check_fano()
    print("Fano: 16384 offsets, 64 rejected, simple cycles", cycle_count, "vertex deletion-coloring counts", counts)
    for order in (5, 7, 9, 11, 13):
        check_core([(i, (i + 1) % order, (i + 2) % order) for i in range(order)], order - 1)
    print("5 cyclic unsplit families, all site subfamilies checked through order 13")
