"""Exhaust the pin-only sandwich constructor on all three-bit relations."""

from itertools import product
from random import Random


def pin(mask, data, newly_pinned, new_data):
    if (data ^ new_data) & mask & newly_pinned:
        return None
    return mask & ~newly_pinned, data & ~newly_pinned


def restrict(terms, fixed, vals):
    result = []
    for mask, data in terms:
        term = pin(mask, data, fixed, vals)
        if term is not None:
            result.append(term)
    return result


def extension_values(mask):
    value = mask
    while True:
        yield value
        if not value:
            break
        value = (value - 1) & mask


def separator(terms, forbidden, mask, data):
    if not forbidden:
        return [(mask, data, 1)]
    if not terms:
        return [(mask, data, 0)]
    if any(m == 0 for m, _ in terms):
        assert (0, 0) not in forbidden
        return [(mask, data, 1)]
    width = max(m.bit_count() for m, _ in forbidden)
    query_mask, _ = terms[0]
    leaves = []
    for answer in extension_values(query_mask):
        pos = restrict(terms, query_mask, answer)
        neg = restrict(forbidden, query_mask, answer)
        assert all(m.bit_count() < width for m, _ in neg)
        leaves += separator(pos, neg, mask | query_mask, data | answer)
    return leaves


def distance(a, b):
    am, av = a
    bm, bv = b
    return ((am ^ bm) | (am & bm & (av ^ bv))).bit_count()


def scan(centers, radius, i=0, mask=0, data=0):
    if i == len(centers):
        return [(mask, data)]
    cm, cv = centers[i]
    if ((cv ^ data) & mask & cm).bit_count() > radius or not cm & ~mask:
        return scan(centers, radius, i + 1, mask, data)
    unread = cm & ~mask
    bit = unread & -unread
    return (scan(centers, radius, i, mask | bit, data) +
            scan(centers, radius, i, mask | bit, data | bit))


def cube_words(cube, n):
    mask, vals = cube
    return {w for w in range(1 << n) if w & mask == vals}


def maximal_cubes(positive, n):
    contained = set()
    for statuses in product((-1, 0, 1), repeat=n):
        mask = sum(1 << i for i, b in enumerate(statuses) if b >= 0)
        vals = sum(1 << i for i, b in enumerate(statuses) if b == 1)
        if cube_words((mask, vals), n) <= positive:
            contained.add((mask, vals))
    return {cube for cube in contained
            if all((cube[0] ^ bit, cube[1] & ~bit) not in contained
                   for bit in (1 << i for i in range(n)) if cube[0] & bit)}


def greedy_cube(word, forbidden, n):
    mask, vals = (1 << n) - 1, word
    for i in range(n):
        m = mask & ~(1 << i)
        if all((vals ^ v) & m & f for f, v in forbidden):
            mask, vals = m, vals & m
    return mask, vals


def one_input(n, forbidden, radius):
    pos = {w for w in range(1 << n)
           if all((w ^ v) & f for f, v in forbidden)}
    maximal = maximal_cubes(pos, n)
    centers = []
    rounds = strict = early = 0
    while True:
        rounds += 1
        known = {q for q in maximal if any(distance(q, c) <= radius for c in centers)}
        union = {w for q in known for w in cube_words(q, n)}
        leaves = []
        for mask, vals in scan(centers, radius):
            terms = restrict(known, mask, vals)
            assert all(m.bit_count() <= radius for m, _ in terms)
            if not centers:
                leaves.append((mask, vals, 0))
            else:
                leaves += separator(terms, restrict(forbidden, mask, vals), mask, vals)
        represented = set()
        missing = None
        for mask, vals, bit in leaves:
            words = cube_words((mask, vals), n)
            if bit:
                assert not represented & words
                represented |= words
            elif missing is None and pos & words:
                # The abstract pinned-feasibility oracle supplies one witness.
                missing = min(pos & words)
        assert union <= represented <= pos
        strict += union < represented
        if missing is None:
            assert represented == pos
            early += known < maximal
            return rounds, strict, early
        cube = greedy_cube(missing, forbidden, n)
        assert cube in maximal and all(distance(cube, c) > radius for c in centers)
        centers.append(cube)


if __name__ == "__main__":
    rng = Random(9113)
    counts = []
    for table in range(256):
        forbidden = [(7, w) for w in range(8) if not (table >> w & 1)]
        for radius in (0, 1, 2):
            counts.append(one_input(3, forbidden, radius))
    for _ in range(300):
        n = rng.randrange(3, 7)
        forbidden = []
        for _ in range(rng.randrange(2, 11)):
            mask = sum(1 << i for i in rng.sample(range(n), rng.randrange(1, 4)))
            forbidden.append((mask, mask & rng.randrange(1 << n)))
        counts.append(one_input(n, forbidden, rng.randrange(3)))
    rounds, strict, early = map(sum, zip(*counts))
    assert strict and early
    print(f"{len(counts)} constructions, {rounds} partial-list rounds")
    print(f"{strict} strict sandwiches, {early} exact trees before all maximal cubes were listed")
