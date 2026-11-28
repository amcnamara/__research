"""Exact chart classification, finite obstruction, and histogram controls."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import prod


RAYS = ((1, 0), (0, 1), (1, 1), (1, -1))
PROFILES = tuple(row for row in product((1, -1), repeat=3) if prod(row) == 1)
PERMS = tuple(permutations(range(4)))
PASSING = {(1, 1, -1), (1, -1, 1), (1, -1, -1)}


def normalized(values):
    return tuple(x * values[0] for x in values)


@cache
def circuit(rays):
    good = []
    for b, c in product((1, -1), repeat=2):
        signs = (1, b, c)
        if all(sum(s * RAYS[r][k] for r, s in zip(rays, signs)) % 3 == 0 for k in (0, 1)):
            good.append(signs)
    result, = good
    return result


def check_charts():
    accepted = total = 0
    for rays in combinations(range(4), 3):
        for profiles in product(range(4), repeat=3):
            for b, c in product((1, -1), repeat=2):
                literals = (1, b, c)
                menus = []
                for t in range(3):
                    patterns = set()
                    vectors = [(s * RAYS[r][0], s * RAYS[r][1])
                               for r, h, lit in zip(rays, profiles, literals)
                               for s in [lit * PROFILES[h][t]]]
                    for u, v in product(range(3), repeat=2):
                        values = [(u * a + v * b) % 3 for a, b in vectors]
                        if all(values) and sum(values) % 3:
                            patterns.add(normalized([1 if x == 1 else -1 for x in values]))
                    menus.append(patterns)
                observed = all(len(m) == 1 for m in menus) and set.union(*menus) == PASSING
                assert observed == (len(set(profiles)) == 3 and literals == circuit(rays))
                accepted += observed
                total += 1
    assert (accepted, total) == (96, 1024)
    print(f"{accepted} saturated canonical rows among {total} signed profile cases.")


def make_template():
    result = {}
    for perm in PERMS:
        faces = []
        for omit in range(4):
            rays = tuple(i for i in range(4) if i != omit)
            row = tuple((4 * r + perm[r], sign) for r, sign in zip(rays, circuit(rays)))
            faces.append(row)
        result[perm] = faces
    assert len({row for faces in result.values() for row in faces}) == 96
    return result


def check_diagonal(template):
    perm = PERMS[0]
    faces = template[perm]
    for signs in product((1, -1), repeat=4):
        failed = [all(signs[i // 4] * s == signs[row[0][0] // 4] * row[0][1] for i, s in row)
                  for row in faces]
        assert sum(failed) == 1
        for deleted, row in enumerate(faces):
            all_equal = len({signs[i // 4] * s for i, s in row}) == 1
            assert (sum(failed) - failed[deleted] == 0) == all_equal


def all_type_words(template):
    # Pack the value of a site on all 65536 assignments into one big integer.
    size = 1 << 16
    full = (1 << size) - 1
    plus = []
    for i in range(16):
        half = 1 << i
        column = ((1 << half) - 1) << half
        span = 2 * half
        while span < size:
            column |= column << span
            span *= 2
        plus.append(column)
    totals = [0] * 7
    for faces in template.values():
        seen = 0
        for row in faces:
            a, b, c = [plus[i] if sign == 1 else full ^ plus[i] for i, sign in row]
            fail = (a & b & c) | (full ^ (a | b | c))
            assert not (seen & fail)
            seen |= fail
            carry = fail
            for k, old in enumerate(totals):
                totals[k], carry = old ^ carry, old & carry
            assert carry == 0
        assert seen == full
    assert all(x == (full if (24 >> i) & 1 else 0) for i, x in enumerate(totals))
    print(f"All {size} type words have exactly 24 failed rows, one per permutation diagonal.")


def check_symmetries(template):
    ray_action = {}
    lookup = {tuple(s * x % 3 for x in v): (i, s) for i, v in enumerate(RAYS) for s in (1, -1)}
    for a, b, c, d in product(range(3), repeat=4):
        if (a * d - b * c) % 3 == 0:
            continue
        values = [lookup[((a*x + b*y) % 3, (c*x + d*y) % 3)] for x, y in RAYS]
        perm, gauge = zip(*values)
        ray_action[perm] = gauge
    assert set(ray_action) == set(PERMS)
    key = lambda row: tuple(i for i, _ in row)
    signed = {key(row): tuple(s for _, s in row) for faces in template.values() for row in faces}
    starts = template[PERMS[0]]
    for row in starts:
        counts = Counter()
        for rp, gauge in ray_action.items():
            for hp in PERMS:
                mapped = sorted((4 * rp[i // 4] + hp[i % 4], s * gauge[i // 4]) for i, s in row)
                sites = key(mapped)
                assert normalized([s for _, s in mapped]) == signed[sites]
                counts[sites] += 1
        assert set(counts) == set(signed) and set(counts.values()) == {6}
    print("All 576 palette renamings preserve clause signs up to switches and give equal counts.")


def two_covers(template):
    good, bad = [], []
    # Add both copies of every clause, carrying the base row's index. The
    # signs on the sites are sheet labels and are separate from literal signs.
    for diagonal, faces in template.items():
        for row in faces:
            constant = len({s for _, s in row}) == 1
            for sheet in (1, -1):
                good.append(tuple(((i, -sheet if constant and k == 0 else sheet), s)
                                  for k, (i, s) in enumerate(row)))
                bad.append(tuple(((i, -sheet if diagonal == PERMS[0] and i == 0 else sheet), s)
                                 for i, s in row))
    assert all(len({s * sheet for (_, sheet), s in row}) == 2 for row in good)
    base = Counter(row for faces in template.values() for row in faces)
    for cover in (good, bad):
        stars = Counter()
        neighbors = {}
        for row in cover:
            projection = tuple((i, s) for (i, _), s in row)
            for site, _ in row:
                stars[site, projection] += 1
                neighbors.setdefault(site, set()).update(v for v, _ in row)
        assert len(neighbors) == 32
        assert all(stars[((i, sheet), row)] == 1 for row in base for i, _ in row for sheet in (1, -1))
        connected = {next(iter(neighbors))}
        while True:
            more = set.union(*(neighbors[v] for v in connected))
            if more == connected:
                break
            connected = more
        assert len(connected) == 32
    # In the bad cover, each diagonal consists of two separate tetrahedra.
    for start in range(0, len(bad), 8):
        for sheet in (0, 1):
            faces = bad[start + sheet:start + 8:2]
            sites = sorted({v for row in faces for v, _ in row})
            assert len(sites) == 4
            for signs in product((1, -1), repeat=4):
                word = dict(zip(sites, signs))
                assert sum(len({s * word[v] for v, s in row}) == 1 for row in faces) == 1
    print("Connected 32-site covers have identical signed stars; one has a perfect word,"
          " the other always loses 48 of 192 rows.")


if __name__ == "__main__":
    check_charts()
    template = make_template()
    check_diagonal(template)
    all_type_words(template)
    check_symmetries(template)
    two_covers(template)
