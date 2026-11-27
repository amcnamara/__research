"""Exact finite controls for the clause-parity layer checksum and forest lemma."""
from collections import defaultdict
from itertools import combinations, product


SHAPES = ((0, 1, 4), (0, 2, 8), (0, 1, 3), (0, 1, 7), (0, 1, 8),
          (0, 1, 6), (0, 1, 2), (0, 3, 6), (0, 3, 9), (0, 2, 9),
          (0, 3, 7), (0, 2, 5), (0, 1, 10), (0, 1, 11), (0, 2, 6),
          (0, 2, 7), (0, 1, 9), (0, 4, 8))


def fiber(n, masks, observed):
    pivots = {}
    for i, mask in enumerate(masks):
        rhs = (observed >> i) & 1
        while mask:
            lead = mask.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = mask, rhs
                break
            old_mask, old_rhs = pivots[lead]
            mask ^= old_mask
            rhs ^= old_rhs
        if not mask and rhs:
            return []
    words = [0]
    for site in range(n):
        if site not in pivots:
            words += [w | (1 << site) for w in words]
            continue
        mask, rhs = pivots[site]
        words = [w | ((rhs ^ ((w & mask).bit_count() % 2)) << site) for w in words]
    return sorted(words)


def cyclic_control():
    n = 13
    cube = (1 << n) - 1
    rows, corners = [], []
    for layer, shape in enumerate(SHAPES):
        pattern = 1 if layer < 12 else 7 if layer < 16 else 3 if layer == 16 else 4
        for shift in range(n):
            sites = [(s + shift) % n for s in shape]
            rows.append(sum(1 << s for s in sites))
            corners.append(sum(1 << s for j, s in enumerate(sites) if pattern >> j & 1))
    assert len(set(rows)) == len(rows) == 234
    for i in range(n):
        assert sum(bool((1 << i) & c) for c in corners) * 2 == sum(bool((1 << i) & r) for r in rows)
    target = sum((1 ^ (c.bit_count() % 2)) << j for j, c in enumerate(corners))
    layer_masks = [cube << (i * n) for i in range(len(SHAPES))]

    def normalize(observed):
        return observed ^ sum(mask for mask in layer_masks if (mask & observed).bit_count() % 2)

    def raw_parities(word):
        return sum(((word & r).bit_count() % 2) << j for j, r in enumerate(rows))

    by_checksum = defaultdict(list)
    distance = len(rows)
    passing = []
    syndromes = []
    for word in range(1 << n):
        if all(word & r != c for r, c in zip(rows, corners)):
            passing.append(word)
        raw = raw_parities(word)
        syndromes.append(raw)
        distance = min(distance, (target ^ raw).bit_count())
        by_checksum[normalize(raw)].append(word)
    assert passing == [0] and distance == 13
    corrected_rows = [cube ^ r for r in rows]
    for gauge, raw in enumerate(syndromes):
        observed = normalize(target ^ raw)
        pair = sorted((gauge, cube ^ gauge))
        assert by_checksum[observed] == pair
        if gauge % 127 == 0:
            assert fiber(n, corrected_rows, observed) == pair
    assert fiber(n, rows, target) == []
    return len(rows), len(syndromes), distance


def forest_control():
    forests = [((0, 1, 2), (2, 3, 4), (4, 5, 6)),
               ((0, 1, 2), (0, 3, 4), (0, 5, 6)),
               ((0, 1, 2), (2, 3, 4), (5, 6, 7)),
               ((0, 1, 2), (3, 4, 5), (6, 7, 8))]
    checks = 0
    for scopes in forests:
        n = 1 + max(max(scope) for scope in scopes)
        words = range(1 << n)
        universe = (1 << len(words)) - 1

        def prescriptions(scope):
            out = [0] * (1 << len(scope))
            for w in words:
                local = sum(((w >> s) & 1) << j for j, s in enumerate(scope))
                out[local] |= 1 << w
            return out

        pairs = [pin for pair in combinations(range(n), 2) for pin in prescriptions(pair)]
        for corners in product(*(prescriptions(scope) for scope in scopes)):
            possible = universe ^ (corners[0] | corners[1] | corners[2])
            assert all(p & possible for p in pairs)
            checks += len(pairs)
    return checks


def local_marginal_control():
    # The points are K6 edges, and the lines are its perfect matchings.
    points = list(combinations(range(6), 2))
    lines = [edges for edges in combinations(points, 3)
             if len(set().union(*edges)) == 6]
    incidence = [(point, index) for index, line in enumerate(lines) for point in line]
    row_sets = [{i for i, (p, _) in enumerate(incidence) if p == point} for point in points]
    row_sets += [{i for i, (_, j) in enumerate(incidence) if j == index}
                 for index in range(len(lines))]
    n = len(incidence)
    masks = [sum(1 << i for i in row) for row in row_sets]
    assert n == 45 and len(masks) == 30 and all(len(row) == 3 for row in row_sets)
    assert not fiber(n, masks, 1)  # Every raw bit occurs twice, but one row needs odd parity.

    tables = {}
    checks = 0
    for size in range(4):
        for seed in combinations(range(n), size):
            closure = set(seed)
            while True:
                new_sites = set().union(*(r for r in row_sets if len(r & closure) >= 2))
                if new_sites <= closure:
                    break
                closure.update(new_sites)
            assert len(closure) <= 5
            internal = [(j, row) for j, row in enumerate(row_sets) if row <= closure]
            labels = sorted(closure)
            rows = [sum(1 << labels.index(i) for i in row) for _, row in internal]
            rhs = sum((j == 0) << index for index, (j, _) in enumerate(internal))
            extensions = fiber(len(labels), rows, rhs)
            assert extensions and 32 % len(extensions) == 0
            counts = [0] * (1 << size)
            for word in extensions:
                assignment = sum(((word >> labels.index(v)) & 1) << j for j, v in enumerate(seed))
                counts[assignment] += 32 // len(extensions)
            assert size > 2 or all(x == 32 // (1 << size) for x in counts)
            for j in range(size):
                smaller = seed[:j] + seed[j+1:]
                for value, count in enumerate(tables[smaller]):
                    low = value & ((1 << j) - 1)
                    with_zero = low | ((value ^ low) << 1)
                    assert counts[with_zero] + counts[with_zero | (1 << j)] == count
                    checks += 1
            tables[seed] = counts
    for j, row in enumerate(row_sets):
        for assignment, count in enumerate(tables[tuple(sorted(row))]):
            assert not count or assignment.bit_count() % 2 == (j == 0)
    return len(tables), checks


if __name__ == '__main__':
    rows, gauges, distance = cyclic_control()
    print(f'{rows} distinct clauses, {gauges} raw words and gauges, parity distance {distance}')
    print(f'{forest_control()} exact two-pin forest extensions')
    tables, checks = local_marginal_control()
    print(f'{tables} consistent local tables, {checks} exact marginal comparisons, globally inconsistent parity')
