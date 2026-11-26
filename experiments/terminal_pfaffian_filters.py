"""Check two-copy terminal tests for the three-readout induced-even problem."""

from itertools import combinations


ORDINARY = [222, 137, 81, 195, 5, 192, 173, 107]
LABELS = [4, 3, 7, 2, 6, 0, 3, 5]


def signatures(rows, labels):
    n = len(rows)
    graph = [r | (p << n) for r, p in zip(rows, labels)]
    graph += [sum(((p >> i) & 1) << j for j, p in enumerate(labels)) for i in range(3)]
    pfaffians = [0] * (1 << (n+3))
    pfaffians[0] = 1
    for mask in range(1, len(pfaffians)):
        if mask.bit_count() % 2 == 0:
            first = mask & -mask
            rest = mask ^ first
            adjacent = graph[first.bit_length()-1] & rest
            while adjacent:
                edge = adjacent & -adjacent
                pfaffians[mask] ^= pfaffians[rest ^ edge]
                adjacent ^= edge
    sectors = [set(), set()]
    actual = set()
    for s in range(1 << n):
        parity = s.bit_count() % 2
        patterns = (1, 2, 4, 7) if parity else (0, 6, 5, 3)
        signature = sum(pfaffians[s | (t << n)] << i for i, t in enumerate(patterns))
        sectors[parity].add(signature)
        if all(not ((s & r).bit_count() % 2) for i, r in enumerate(rows) if s >> i & 1):
            value = 0
            for i, p in enumerate(labels):
                if s >> i & 1:
                    value ^= p
            actual.add(value)
    return sectors, actual


def eval_vectors():
    monomials = [0] + [1 << i for i in range(4)] + [1 << i | 1 << j
                                                        for i, j in combinations(range(4), 2)]
    return [sum(int(x & m == m) << j for j, m in enumerate(monomials)) for x in range(16)]


def main():
    no, no_labels = signatures(ORDINARY + [0], LABELS + [0])
    yes, yes_labels = signatures(ORDINARY + [0], LABELS + [1])
    assert no_labels == set(range(8)) - {1}
    assert yes_labels == set(range(8))
    assert no == [set(range(16)) - {4, 8, 12}, set(range(16)) - {1, 8, 9}]
    assert all(s <= t for s, t in zip(no, yes))
    vectors = eval_vectors()
    checked = 0
    for coefficients in range(1 << 11):
        for baseline, extended in zip(no, yes):
            a = any((vectors[x] & coefficients).bit_count() % 2 for x in baseline)
            b = any((vectors[x] & coefficients).bit_count() % 2 for x in extended)
            assert a == b == bool(coefficients)
            checked += 1
    print('Directly attainable labels:', sorted(no_labels), sorted(yes_labels))
    print('Missing even and odd terminal signatures:',
          [sorted(set(range(16)) - s) for s in no])
    print('Quadratic test and parity combinations:', checked)


if __name__ == '__main__':
    main()
