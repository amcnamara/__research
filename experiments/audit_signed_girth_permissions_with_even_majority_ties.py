"""Independent owner, tie, deletion and raw-cycle checks on a fixed permission host."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

from check_binary_rank_selectors_on_both_affine_sat_restrictions import fixture
from majority_projections_on_raw_high_girth_sat_permissions import two_polarities
from three_named_cells_in_a_proper_sat_permission_grid import permission_index


LINES = ((1, 2, 3), (1, 4, 5), (1, 6, 7), (2, 4, 6),
         (2, 5, 7), (3, 4, 7), (3, 5, 6))
DIFFERENCES = {0, 3, 5, 6, 7}


def scope_index(n, row):
    ordered = sorted(row, key=abs)
    a, b, c = map(abs, ordered)
    # Sum lexicographic prefix block sizes, including the unused signed coordinates.
    rank = sum(comb(n-i, 2) for i in range(1, a))
    rank += sum(n-j for j in range(a+1, b)) + c-b-1
    return 8*rank + sum((v > 0) * w for v, w in zip(ordered, (4, 2, 1)))


def odd_relation(bit):
    return [(x, y, (2*y-x) % 11) for x, y in product(range(11), repeat=2)
            if int((y-x) % 11 in DIFFERENCES) == bit]


def even_relation():
    # Prolong the diagonal transversal of the order-five quasigroup by infinity (5).
    return [(x, y, (2*y-x) % 5 if x != y else 5) for x, y in product(range(5), repeat=2)] + [
        item for x in range(5) for item in ((x, 5, x), (5, x, x))] + [(5, 5, 5)]


def box_minimum(k, triples):
    # Fix the first and third sets, then minimize over all middle sets. The masks
    # used here rely only on the two-to-one-coordinate uniqueness of a Latin graph.
    half = (k+1)//2
    subsets = [sum(1 << i for i in s) for s in combinations(range(k), half)]
    best = k*k
    certificate = None
    for left in subsets:
        middle = [0]*k
        for x, y, z in triples:
            if left >> x & 1:
                assert not middle[y] >> z & 1
                middle[y] |= 1 << z
        for right in subsets:
            contributions = [(m & right).bit_count() for m in middle]
            order = sorted(range(k), key=contributions.__getitem__)[:half]
            value = sum(contributions[j] for j in order)
            if value < best:
                best = value
                certificate = left, sum(1 << j for j in order), right
    assert certificate is not None
    return best, certificate


def split_name(old, outer, inner):
    return (old-1)*66 + outer*6 + inner + 1


def read_owner(row):
    signed = sorted(row, key=abs)
    names, tail = zip(*(divmod(abs(v)-1, 66) for v in signed))
    old = tuple(n+1 for n in names)
    if old not in LINES:
        return None
    (x, a), (y, b), (z, c) = (divmod(v, 6) for v in tail)
    if (z+x-2*y) % 11:
        return None
    if a == 5 or b == 5:
        expected = b if a == 5 else a
    else:
        expected = 5 if a == b else (2*b-a) % 5
    color = int((y-x) % 11 in DIFFERENCES)
    if c != expected or any(int(v < 0) != color for v in signed):
        return None
    return 2*LINES.index(old) + color


def tables():
    odd = [odd_relation(bit) for bit in range(2)]
    even = even_relation()
    assert len(even) == 36
    for i, j in combinations(range(3), 2):
        assert len({(t[i], t[j]) for t in even}) == 36
    expected = {(owner, tuple((-1 if owner%2 else 1)*(11*(v-1)+a+1)
                               for v, a in zip(scope, t)))
                for j, scope in enumerate(LINES) for owner in (2*j, 2*j+1) for t in odd[owner%2]}
    assert expected == set(two_polarities(LINES))
    owner_rows = defaultdict(list)
    pairs = set()
    positions = set()
    for j, scope in enumerate(LINES):
        for bit, outer in enumerate(odd):
            owner = 2*j+bit
            for x, y in product(outer, even):
                row = tuple((-1 if bit else 1)*split_name(v, a, b)
                            for v, a, b in zip(scope, x, y))
                assert read_owner(row[::-1]) == owner
                assert read_owner((-row[0], row[1], row[2])) is None
                coord = scope_index(462, row)
                assert coord == permission_index(462, row[::-1])
                assert coord not in positions
                positions.add(coord)
                owner_rows[owner].append(row)
                for pair in combinations(map(abs, row), 2):
                    assert pair not in pairs
                    pairs.add(pair)
    assert len(positions) == 30492
    assert {o: len(r) for o, r in owner_rows.items()} == {o: (1980 if o%2 else 2376) for o in range(14)}
    for owner in (0, 1):
        x, y, z = owner_rows[owner][0]
        sign = -1 if owner % 2 else 1
        last = abs(z)-1
        for offset in range(1, 6):
            other = sign*(last//6*6 + (last+offset)%6 + 1)
            assert read_owner((x, y, other)) is None
            assert permission_index(462, (x, y, other)) not in positions
    assert read_owner((1, 2, 3)) is None
    # Release opposite old corners separately on exactly the same sparse map.
    for owner in (0, 1):
        remaining = set(positions)
        remaining.difference_update(scope_index(462, row) for row in owner_rows[owner])
        assert len(positions - remaining) == (2376, 1980)[owner]
        assert all(scope_index(462, row) in remaining for row in owner_rows[1-owner])
    return odd, even, owner_rows


def cycle_certificate(rows):
    # Restrict to one inner bank of a live owner. Shared vertices in the three
    # pairwise overlaps must differ for the three clause nodes to make a real cycle.
    for three in combinations(rows[:36], 3):
        intersections = [set(map(abs, a)) & set(map(abs, b)) for a, b in combinations(three, 2)]
        if all(len(s) == 1 for s in intersections) and len(set.union(*intersections)) == 3:
            return [scope_index(462, row) for row in three]
    raise AssertionError("no six-cycle")


def signed_holds(row, bits):
    return any(bits[abs(v)] == (v > 0) for v in row)


def audit():
    odd, even, banks = tables()
    small, inner = box_minimum(6, even)
    assert small == 2
    for bit in range(2):
        minimum, outer = box_minimum(11, odd[bit])
        assert minimum == 2
        bits = {}
        for j in range(3):
            for i, a in product(range(11), range(6)):
                falsifying = (outer[j] >> i & 1) and (inner[j] >> a & 1)
                bits[split_name(j+1, i, a)] = bit if falsifying else 1-bit
            ties = [sum(bits[split_name(j+1, i, a)] == bit for a in range(6)) for i in range(11)]
            assert sorted(ties) == [0]*5 + [3]*6
        fails = [scope_index(462, row) for row in banks[bit] if not signed_holds(row, bits)]
        assert len(fails) == 4
        print("owner", bit, "sharp tie cost", fails, "six-cycle", cycle_certificate(banks[bit]))

    # Directly score all 128 broadcasts on all fourteen old rows. Both opposite
    # releases of the first line make the old instance satisfiable.
    old = [tuple((-1 if bit else 1)*v for v in line) for line in LINES for bit in range(2)]
    failed_masks = []
    for w in range(128):
        bits = {v: w >> (v-1) & 1 for v in range(1, 8)}
        failed_masks.append(sum((not signed_holds(row,bits)) << i for i,row in enumerate(old)))
    assert all(failed_masks)
    assert {p for p in range(14) if 1 << p in failed_masks} == set(range(14))
    assert all(any(not m & ~released for m in failed_masks) == bool(released) for released in range(1 << 14))

    # Release selected physical rows without releasing any entire bank. A single
    # changed clone makes this physical instance satisfiable while every broadcast fails.
    bits = {1+i: int(i//66 >= 3) for i in range(462)}
    bits[1] ^= 1
    deleted = Counter({o: sum(not signed_holds(row, bits) for row in rows) for o, rows in banks.items()})
    assert sum(deleted.values()) == 2400 and all(n < len(banks[o]) for o, n in deleted.items())
    for mask in failed_masks:
        assert any(mask >> o & 1 and n < len(banks[o]) for o,n in deleted.items())
    print("old subpermissions", 1 << 14, "raw partial deletion", +deleted,
          "physical names", len(bits), "dense coordinates", 8*comb(len(bits),3))


def affine_cost():
    host = fixture(0).split_occurrences()
    counts = []
    for mask in (496, 504):
        old = host.required_rows(mask)
        count = sum(55**sum(v < 0 for v in row) * 66**sum(v > 0 for v in row) for row in old)
        counts.append(count)
    names = host.names*11**3
    assert (host.names, names, 8*comb(names,3)) == (542, 721402, 500574770132430400)
    assert counts == [326608766, 325723651]
    print("affine endpoint rows", counts, "positive-coordinate changes", counts[0]-counts[1])


if __name__ == "__main__":
    audit()
    affine_cost()
