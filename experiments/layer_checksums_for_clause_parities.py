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


if __name__ == '__main__':
    rows, gauges, distance = cyclic_control()
    print(f'{rows} distinct clauses, {gauges} raw words and gauges, parity distance {distance}')
    print(f'{forest_control()} exact two-pin forest extensions')
