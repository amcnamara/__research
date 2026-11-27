"""Count native raw and gated extensions over every ternary source word."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import prod


BITS = (0, 1)
TRIPLES = tuple(product(BITS, repeat=3))


def failures(literals, right_word, raw):
    losses = 0
    for i, literal in enumerate(literals):
        active = 1 - literal
        first = (right_word >> i) & 1
        second = 1 - ((right_word >> ((i + 1) % 3)) & 1)
        losses += (active + first + second == 2 if raw
                   else active and first != second)
    return losses


@cache
def choices(literals, raw):
    return tuple(word for word in range(8) if not failures(literals, word, raw))


def compact_triangles(literals):
    return (literals, *((v, 1 - v, 1 - v) for v in literals))


def linear_triangles(literals, private):
    u, v, b = private
    padding = tuple((1 - literal, u, 1 - v) for literal in literals)
    equality = ((1 - u, v, b), (1 - u, v, 1 - b),
                (u, 1 - v, b), (u, 1 - v, 1 - b))
    return (literals, *padding, *equality)


def unrank(sets, index):
    word = []
    for allowed in sets:
        index, digit = divmod(index, len(allowed))
        word.append(allowed[digit])
    assert index == 0
    return tuple(word)


def rank(sets, word):
    index = 0
    for allowed, value in reversed(list(zip(sets, word))):
        index = index * len(allowed) + allowed.index(value)
    return index


def check_local_counts(raw):
    expected = (0, 2, 2, 2) if raw else (0, 2, 4, 8)
    for literals in TRIPLES:
        assert len(choices(literals, raw)) == expected[sum(literals)]


def check_compact(raw):
    total_checked = 0
    for literals in TRIPLES:
        triangles = compact_triangles(literals)
        # Directly score all 4096 joint assignments using the native rules.
        costs = [tuple(failures(triangle, y, raw) for y in range(8))
                 for triangle in triangles]
        good = set()
        min_loss = len(triangles) * 3
        for word in product(range(8), repeat=4):
            loss = sum(cost[y] for cost, y in zip(costs, word))
            min_loss = min(loss, min_loss)
            if loss == 0:
                good.add(word)
        assert min_loss == int(not any(literals))
        expected = (16 if raw else 64) if any(literals) else 0
        assert len(good) == expected
        sets = [choices(triangle, raw) for triangle in triangles]
        assert {unrank(sets, index) for index in range(expected)} == good
        assert {rank(sets, word) for word in good} == set(range(expected))
        total_checked += 8**4
    return total_checked


def check_linear(raw):
    # The full 24-bit right register factors into eight private triangles.
    total_indexed = 0
    for literals in TRIPLES:
        prefix = 0
        minimum = 24
        for private in TRIPLES:
            triangles = linear_triangles(literals, private)
            minimum = min(minimum, sum(min(failures(triangle, y, raw)
                                           for y in range(8))
                                       for triangle in triangles))
            sets = [choices(triangle, raw) for triangle in triangles]
            count = prod(map(len, sets))
            if not any(literals) or private[0] != private[1]:
                assert count == 0
                continue
            assert sum(map(sum, triangles)) == 12
            assert count == (2**8 if raw else 2**12)
            for local_index in range(count):
                word = unrank(sets, local_index)
                assert rank(sets, word) == local_index
            prefix += count
        assert minimum == int(not any(literals))
        assert prefix == ((2**10 if raw else 2**14) if any(literals) else 0)
        total_indexed += prefix
    return total_indexed


def check_linear_scopes():
    # Signs do not change incidences. Source sites 0,1,2 and private u,v,b
    # occupy positions 0 through 5. Other vertices are private right sites.
    guards = [(0, 1, 2), (0, 3, 4), (1, 3, 4), (2, 3, 4)] + [(3, 4, 5)] * 4
    blocks = []
    for number, triangle in enumerate(guards):
        start = 6 + 3 * number
        blocks.extend({guard, start + i, start + (i + 1) % 3}
                      for i, guard in enumerate(triangle))
    assert len(blocks) == 24
    assert all(len(a & b) <= 1 for a, b in combinations(blocks, 2))
    assert max(Counter(site for block in blocks for site in block).values()) == 7


def check_overlapping_sources():
    # Three differently signed clauses on four shared variables.
    clauses = [(1, 2, 3), (-1, 2, 4), (1, -3, -4)]
    for raw in (False, True):
        factor = (16 if raw else 64) ** len(clauses)
        counts = Counter()
        for assignment in product(BITS, repeat=4):
            truth = [tuple(assignment[abs(v) - 1] ^ (v < 0) for v in clause)
                     for clause in clauses]
            count = prod(len(choices(triangle, raw))
                         for literals in truth for triangle in compact_triangles(literals))
            assert count == factor * int(all(map(any, truth)))
            counts[count] += 1
        assert counts == {factor: 10, 0: 6}


def check_reversible_conversion():
    for literals in TRIPLES[1:]:
        triangles = compact_triangles(literals)
        gated = [choices(triangle, False) for triangle in triangles]
        raw = [choices(triangle, True) for triangle in triangles]
        image = set()
        for gated_word in product(*gated):
            raw_index, extra = divmod(rank(gated, gated_word), 4)
            raw_word = unrank(raw, raw_index)
            image.add((raw_word, extra))
            assert unrank(gated, 4 * rank(raw, raw_word) + extra) == gated_word
        assert image == set(product(product(*raw), range(4)))


if __name__ == "__main__":
    check_linear_scopes()
    check_overlapping_sources()
    check_reversible_conversion()
    for predicate in (False, True):
        check_local_counts(predicate)
        checked = check_compact(predicate)
        indexed = check_linear(predicate)
        name = "raw" if predicate else "gated"
        print(f"{name}: {checked} compact full words scored, "
              f"{indexed} linear extensions reversibly indexed")
