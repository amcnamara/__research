"""Exact controls for connected NAE propagation and public affine inference."""

from collections import Counter
from itertools import combinations
from random import Random


def rank(words):
    basis = {}
    for word in words:
        while word:
            pivot = word.bit_length()
            if pivot not in basis:
                basis[pivot] = word
                break
            word ^= basis[pivot]
    return len(basis)


def field_product(x, y):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 0b1011
    return result


def four_bit_map(x):
    r = x & 1
    u = (x >> 1) ^ (7 * r)
    v = field_product(field_product(u, u), u)
    s = r ^ (u == 0)
    return s | ((v ^ (7 * s)) << 1)


def chain(literals, private):
    """Use signed, one-based site indices."""
    rows = []
    first = literals[0]
    for second, fresh in zip(literals[1:-2], private):
        rows.append((first, second, fresh))
        first = -fresh
    rows.append((first, *literals[-2:]))
    return rows


def passes(row, bits):
    values = [bits[abs(literal) - 1] ^ (literal < 0) for literal in row]
    return min(values) != max(values)


def word_bits(word, width):
    return [(word >> j) & 1 for j in range(width)]


def check_tentative_scope_rule():
    # r,x,y,z,t. The last two rows force y=z. The first two then force x!=r.
    rows = [(1, 2, 3), (1, 2, -4), (3, -4, 5), (3, -4, -5)]
    scopes = [{abs(literal) for literal in row} for row in rows]
    edges = {pair for scope in scopes for pair in combinations(sorted(scope), 2)}
    tables = {}
    for size in range(1, 4):
        for sites in combinations(range(1, 6), size):
            if size > 1 and sum(pair in edges for pair in combinations(sites, 2)) < size - 1:
                continue
            table = []
            for word in range(1 << size):
                pins = dict(zip(sites, word_bits(word, size)))
                if all(len({pins[abs(lit)] ^ (lit < 0) for lit in row}) > 1
                       for row, scope in zip(rows, scopes) if scope.issubset(sites)):
                    table.append(pins)
            tables[sites] = table

    def agrees(candidate, pins):
        return all(pins.get(site, bit) == bit for site, bit in candidate.items())

    for r in (0, 1):
        known = {1: r}
        direct = {sites: [row for row in table if agrees(row, known)]
                  for sites, table in tables.items()}
        for sites, table in direct.items():
            for site in sites:
                if site != 1:
                    assert {row[site] for row in table} == {0, 1}
        retained = [trial for trial in direct[(2, 3, 4)]
                    if all(any(agrees(row, trial) for row in table) for table in direct.values())]
        assert {row[2] for row in retained} == {1 ^ r}
    print("5-site native control: tentative three-site scopes force the opposite bit at both seeds")


def chain_table():
    rows = chain(list(range(1, 9)), list(range(9, 14)))
    assert len(rows) == 6 and all(len(set(map(abs, row))) == 3 for row in rows)
    extension = {}
    for exterior in range(256):
        for private in range(32):
            bits = word_bits(exterior, 8) + word_bits(private, 5)
            if all(passes(row, bits) for row in rows):
                extension[exterior] = private
                break
    assert set(range(256)) - extension.keys() == {0, 255}
    return extension


def compile_network(edges, forbidden):
    clauses = []
    records = []
    next_site = 25   # six four-bit terminal labels
    for left, right in edges:
        sites = [4 * v + j + 1 for v in (left, right) for j in range(4)]
        for bad in forbidden:
            literals = [-site if bad >> j & 1 else site for j, site in enumerate(sites)]
            clauses.extend(chain(literals, range(next_site, next_site + 5)))
            records.append((left, right, bad, next_site))
            next_site += 5
    return clauses, records, next_site - 1


def check_four_bit_network():
    permutation = list(map(four_bit_map, range(16)))
    assert sorted(permutation) == list(range(16))
    assert all(permutation[x ^ 15] == permutation[x] ^ 15 for x in range(16))
    allowed = [x | (permutation[x] << 4) for x in range(16)]
    assert rank(w ^ allowed[0] for w in allowed) == 8
    forbidden = [w for w in range(128) if w not in allowed]
    assert len(forbidden) == 120
    extension = chain_table()

    # A tentative chain pins all eight terminals. Each other chain checks
    # extendibility using its own ternaries; their private sites are disjoint.
    retained = [w for w in range(256) if all(w ^ bad in extension for bad in forbidden)]
    assert set(retained) == set(allowed)
    edges = [(left, right) for left in range(3) for right in range(3, 6)]
    clauses, records, num_sites = compile_network(edges, forbidden)
    assert all(len(set(map(abs, row))) == 3 for row in clauses)
    usage = Counter(abs(lit) for row in clauses for lit in row)
    assert set(usage) == set(range(1, num_sites + 1))
    assert set(usage[i] for i in range(1, 25)) == {360}
    assert set(usage[i] for i in range(25, num_sites + 1)) == {2}
    for seed in range(16):
        pins = {0: seed}
        while len(pins) < 6:
            before = len(pins)
            for left, right in edges:
                if left not in pins and right not in pins:
                    continue
                candidates = [w for w in retained
                              if (left not in pins or w & 15 == pins[left])
                              and (right not in pins or w >> 4 == pins[right])]
                assert len(candidates) == 1
                pins[left], pins[right] = candidates[0] & 15, candidates[0] >> 4
            assert len(pins) > before
        bits = [0] * num_sites
        for v, label in pins.items():
            bits[4*v:4*v+4] = word_bits(label, 4)
        for left, right, bad, first_private in records:
            relative = (pins[left] | (pins[right] << 4)) ^ bad
            bits[first_private-1:first_private+4] = word_bits(extension[relative], 5)
        assert all(passes(row, bits) for row in clauses)
    cuts = [sum((u in side) != (v in side) for u, v in edges) / len(side)
            for size in range(1, 4) for side in combinations(range(6), size)]
    assert min(cuts) == 5 / 3
    print(f"4-bit graph rank 8, {len(retained)}/256 public assignments retained")
    print(f"K3,3: all 16 seed words extended on {num_sites} sites and {len(clauses)} proper rows")


def complement_permutation(q, rng):
    half = 1 << (q - 1)
    mask = 2 * half - 1
    targets = list(range(half))
    rng.shuffle(targets)
    table = [0] * (2 * half)
    for src, dest in enumerate(targets):
        if rng.randrange(2):
            dest ^= mask
        table[src], table[src ^ mask] = dest, dest ^ mask
    assert sorted(table) == list(range(2 * half))
    return table


def walsh(values):
    step = 1
    while step < len(values):
        for start in range(0, len(values), 2 * step):
            for i in range(start, start + step):
                x, y = values[i], values[i+step]
                values[i], values[i+step] = x + y, x - y
        step *= 2


def check_public_slices():
    q = 9
    size = 1 << q
    permutation = complement_permutation(q, Random(171819))
    maximum = 0
    for b in range(size):
        values = [1 - 2 * ((b & y).bit_count() % 2) for y in permutation]
        walsh(values)
        if b == 0:
            assert values[0] == size
            values[0] = 0
        maximum = max(maximum, *map(abs, values))
    assert 3 * maximum < size    # Every rank-two affine slice is occupied.
    # Mixed parities of the two endpoint labels represent globally supported
    # decisions after identifying repeated coordinates from the same type.
    rows = [x | (y << q) for x, y in enumerate(permutation)]
    rng = Random(291)
    for _ in range(300):
        masks = rng.sample(range(1, size**2), 2)
        counts = Counter(tuple((mask & w).bit_count() % 2 for mask in masks) for w in rows)
        assert len(counts) == 4 and 4 * min(counts.values()) >= size - 3 * maximum
    print(f"Two 9-bit label types: maximum nontrivial Walsh numerator {maximum}/{size}; "
          f"all rank-two affine slices have positive mass")


if __name__ == "__main__":
    check_tentative_scope_rule()
    check_four_bit_network()
    check_public_slices()
