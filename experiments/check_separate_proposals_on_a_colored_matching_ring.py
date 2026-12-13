"""Enumerate two marker programs and check the shared flags without a join algorithm."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

import networkx as nx

from linear_positive_triples_on_a_programmable_prism import Split, linear
from seeded_exact_one_ports import solutions


def ring(pairs, negative):
    first, second, colors = [], [], []
    default = set()
    chains = []
    flag_pairs = []
    for bank in range(2):
        chain, flags = [], []
        for position in range(pairs):
            base = 18 * (bank * pairs + position) + 1
            for start in (base, base + 9):
                first.extend([[start + 3 * row + col for col in range(3)] for row in range(3)])
                second.extend([[start + 3 * row + col for row in range(3)] for col in range(3)])
                colors.extend([[start + 3 * row + (shade - row) % 3 for row in range(3)]
                               for shade in range(3)])
                shift = bank * 2 if start == base else 0
                default.update(start + 3 * row + (row + shift) % 3 for row in range(3))
            flags.append((base + 1, base + 10))
            colors[-5][0], colors[-2][0] = colors[-2][0], colors[-5][0]
            chain.append((colors[-4], 0))
        chains.append(chain)
        flag_pairs.append(flags)
    start = 36 * pairs + 1
    target = [0, 1, 2, 3, 7, 6, 11, 5, 10, 4, 8, 9]
    if negative:
        target[8], target[11] = target[11], target[8]
    for part, order in ((first, range(12)), (second, (0, 1, 2, 3, 10, 11, 6, 8, 4, 7, 5, 9)),
                        (colors, target)):
        part.extend([[start + entry for entry in order[row::4]] for row in range(4)])
    default.update(range(start, start + 4))
    for chain, port, slot in zip(chains, (start + 9, start + 1), (2, 0), strict=True):
        chain.append((next(row for row in colors[-4:] if port in row), slot))
        outgoing = [row[index] for row, index in chain]
        for (row, index), incoming in zip(chain, outgoing[-1:] + outgoing[:-1], strict=True):
            row[index] = incoming
    center = pairs // 2
    marker = 18 * center + 3
    first[0], first[6 * center] = first[6 * center], first[0]
    first[0][1], first[0][2] = first[0][2], first[0][1]
    rows = tuple(tuple(sorted(row, key=lambda name: name not in default)) for row in first + second + colors)
    assert rows[0][1] == marker and all(set(row) & default == {row[0]} for row in rows)
    return rows, flag_pairs, marker, start


def check(pairs):
    programs, row_lists = [], []
    for negative in (False, True):
        rows, flags, marker, control = ring(pairs, negative)
        row_lists.append(rows)
        split = Split(rows, by_color=True)
        programs.append(split.program)
        assert linear(split.program.circuit().clauses)
        assert split.program.advances(3)
        default = sum(1 << (name - 1) for name in {row[0] for row in rows})
        assert split.lift(default) == split.program.default
        incidence = nx.Graph()
        incidence.add_edges_from((name, -index) for index, row in enumerate(rows, 1) for name in row)
        assert nx.is_connected(incidence)
        distances = nx.single_source_shortest_path_length(incidence, marker)
        assert min(distances[name] for name in range(control, control + 12)) >= pairs
        measured = Counter()
        for word in solutions(rows):
            sector = int(marker in word)
            assert sector == int(control + 9 in word) == int(control + 1 not in word)
            assert all((left in word) == (right in word) for chain in flags for left, right in chain)
            key = tuple(int(left in word) for left, _ in flags[sector])
            measured[sector, key] += 1
            if pairs <= 2:
                lifted = split.lift(sum(1 << (name - 1) for name in word))
                assert ((lifted >> (split.program.marker - 1)) & 1) == sector
        for key in product((0, 1), repeat=pairs):
            assert measured[0, key] == 2 ** (2 * pairs - sum(key))
            assert measured[1, key] == (0 if negative else 2 * measured[0, key])
        assert measured.total() == 6**pairs * (1 if negative else 3)
    assert row_lists[0][:-4] == row_lists[1][:-4]
    assert sum(left != right for left, right in zip(*row_lists, strict=True)) == 2
    assert sum(left != right for left, right in zip(programs[0].successor, programs[1].successor,
                                                   strict=True)) == 4
    print("pairs per chain, off, positive on, negative on", pairs, 6**pairs, 2 * 6**pairs, 0)


def sharp_diagonal():
    for pairs in range(1, 25):
        counts = [comb(pairs, ones) for ones in range(pairs + 1)]
        weights = [Fraction(2 ** (pairs - ones), 3**pairs) for ones in range(pairs + 1)]
        assert sum(size * weight for size, weight in zip(counts, weights, strict=True)) == 1
        rational, radical = 1, 0
        for _ in range(pairs):
            rational, radical = rational + 2 * radical, rational + radical
        even = sum(size * 2 ** ((pairs - ones) // 2) for ones, size in enumerate(counts)
                   if (pairs - ones) % 2 == 0)
        odd = sum(size * 2 ** ((pairs - ones) // 2) for ones, size in enumerate(counts)
                  if (pairs - ones) % 2 == 1)
        assert (even, odd) == (rational, radical)


if __name__ == "__main__":
    sharp_diagonal()
    for size in range(1, 5):
        check(size)
