"""Emit one genuine folded opposition triangle for each signed old clause."""

from collections import Counter, defaultdict
from itertools import product
from random import Random


def truth(bits, j):
    return (bits >> j) & 1


def triangle_inventory(clauses, seed, *, include_owners=False):
    """Keep one moving clause and one disjoint frozen copy, with a common left dictator."""
    rows = [tuple(sorted(row, key=abs)) for row in clauses]
    if not rows or any(len(row) != 3 or 0 in row or len(set(map(abs, row))) != 3 for row in rows):
        raise ValueError("expected nonempty proper signed ternary clauses")
    occurrences = defaultdict(list)
    for c, row in enumerate(rows):
        for j, lit in enumerate(row):
            occurrences[abs(lit)].append((c, j))
    if any(len(group) != 5 for group in occurrences.values()):
        raise ValueError("expected five occurrences per old variable")
    rng = Random(seed)
    frozen = next(iter(rows))
    frozen_hole = sum((lit < 0) << j for j, lit in enumerate(frozen))
    banks = {v: [[], []] for v in occurrences}
    contents = {}
    domains = []
    clauses_by_scope = Counter(tuple(sorted(map(abs, row))) for row in rows)
    if max(clauses_by_scope.values()) > 5:
        raise ValueError("too many records on an unsigned scope")

    for c, row in enumerate(rows):
        hole = sum((lit < 0) << j for j, lit in enumerate(row))
        domain = sum(1 << (x + 8*y) for x, y in product(range(8), repeat=2)
                     if x != hole and y != frozen_hole)
        domains.append(domain)
        masks = [0, 0, 0]
        for x in range(8):
            if x == hole:
                continue
            first = next(j for j in range(3) if truth(x ^ hole, j))
            colors = ((0, 0, 1), (0, 1, 1), (0, 1, 0))[first]
            for j, color in enumerate(colors):
                if color:
                    masks[j] |= domain & sum(1 << (x + 8*y) for y in range(8))
        for j, mask in enumerate(masks):
            contents[(c, j)] = (c, mask)
        for j, lit in enumerate(row):
            # The folded representative f(x,y)=1-x has top value zero.
            bank = 1 ^ int(lit < 0)
            banks[abs(lit)][bank].append(((c, j), (c, (j+1) % 3), c, j))

    for v, two_banks in banks.items():
        c, axis = occurrences[v][0]
        for side, bank in enumerate(two_banks):
            forced = sum(1 << i for i in range(64) if truth(domains[c], i)
                         and (1 ^ truth(i, axis)) == side)
            while len(bank) < 15:
                first = (len(rows) + v, side, len(bank), 0)
                second = (len(rows) + v, side, len(bank), 1)
                contents[first] = (c, 0)
                contents[second] = (c, forced)
                bank.append((first, second, c, axis))
            rng.shuffle(bank)

    # A global index is reused away from both its star and its unsigned right scope.
    # Within a right scope this stronger separation avoids all cross-chart name collisions.
    # Keep a color bitset per roster and right scope. A triangle tag can belong to
    # two different rosters, so every such membership contributes a forbidden color.
    memberships = defaultdict(list)
    rosters = [[tag for bank in sides for a, b, _, _ in bank for tag in (a, b)]
               for sides in banks.values()]
    for number, roster in enumerate(rosters):
        if len(set(roster)) != len(roster):
            raise ArithmeticError("one copied site occurs twice in a star")
        for tag in roster:
            memberships[tag].append(number)
    roster_colors = [0]*len(rosters)
    scopes = [tuple(map(abs, row)) for row in rows]
    scope_colors = defaultdict(int)
    indices = {}
    for tag in sorted(contents):
        scope = scopes[contents[tag][0]]
        used = scope_colors[scope]
        for number in memberships[tag]:
            used |= roster_colors[number]
        first_free = (used+1) & ~used
        indices[tag] = first_free.bit_length()-1
        scope_colors[scope] |= first_free
        for number in memberships[tag]:
            roster_colors[number] |= first_free
    palette_size = max(indices.values()) + 1
    if palette_size > 512:
        raise ArithmeticError("bounded-degree coloring exceeded its fixed index alphabet")
    assert sum(mask.bit_count() for mask in scope_colors.values()) == len(contents)
    assert all(len({indices[tag] for tag in frame}) == 60 for frame in rosters)
    del memberships, scope_colors, roster_colors, scopes, rosters, indices

    tags = sorted(contents)
    physical = rng.sample(range(1, len(tags)+1), len(tags))
    spelling = dict(zip(tags, physical, strict=True))
    gauge = {tag: rng.randrange(2) for tag in tags}
    measurements = 0
    source = []
    for v, sides in banks.items():
        frame = []
        for side, bank in enumerate(sides):
            for a, b, c, axis in bank:
                record = rows[c]
                assert abs(record[axis]) == v and contents[a][0] == contents[b][0] == c
                diff = contents[a][1] ^ contents[b][1]
                domain = domains[c]
                assert diff not in (0, domain) and domain.bit_count() == 49
                for i in range(64):
                    if truth(domain, i):
                        assert (1 ^ truth(i, axis)) != side or truth(diff, i)
                        measurements += 1
                reverse = rng.randrange(2)
                for tag in (a, b):
                    mask = contents[tag][1]
                    flip = reverse ^ gauge[tag] ^ (mask != min(mask, domain ^ mask))
                    frame.append(-spelling[tag] if flip else spelling[tag])
        assert len(set(map(abs, frame))) == 60
        source.append((v, (tuple(frame), tuple(-s for s in frame))))
    rng.shuffle(source)
    frames = [frame for _, pair in source for frame in pair]
    result = frames, measurements, palette_size
    if include_owners:
        return (*result, tuple(v for v, _ in source))
    return result
