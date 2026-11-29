"""Check anonymous pair propagation against exhaustive partitions and finite group tables."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_matching_errors_in_four_lift_quartets import encoded_rows, native_scores
from check_partial_intercepts_on_four_lifts import literal_counts, scrambled_rows
from four_lift_pair_propagation import fiber_charts, passing_from_rows
from matching_errors_in_four_lift_quartets import ReceivedFourLift


def canonical(pairs):
    return tuple(sorted(tuple(sorted(pair)) for pair in pairs))


def pairings(names):
    if not names:
        yield ()
        return
    first, *other = names
    for j, partner in enumerate(other):
        for rest in pairings(other[:j] + other[j+1:]):
            yield ((first, partner), *rest)


def valid_partition(scopes, pairs):
    coordinates = {v: (i, side) for i, pair in enumerate(pairs) for side, v in enumerate(pair)}
    groups = defaultdict(list)
    for scope in scopes:
        word = sorted(coordinates[v] for v in scope)
        key = tuple(i for i, _ in word)
        if len(set(key)) < 3:
            return False
        groups[key].append(tuple(side for _, side in word))
    return all(len(words) == len(set(words)) == 4 and len({sum(w) % 2 for w in words}) == 1
               for words in groups.values())


def check_charts(rows, target, expected_count):
    target = list(target)
    candidates = [canonical(pairs) for pairs in fiber_charts(iter(rows))]
    assert len(candidates) == len(set(candidates)) == expected_count
    assert canonical(target) in candidates
    scopes = [tuple(map(abs, row)) for row in rows]
    assert all(valid_partition(scopes, pairs) for pairs in candidates)
    try:
        ReceivedFourLift(rows)
    except ValueError as error:
        assert "neighborhood" in str(error)
    else:
        raise AssertionError("whole-shore neighborhood collisions were expected")
    word, stats = passing_from_rows(iter(rows))
    ordinary, parity = literal_counts(rows, word)
    assert ordinary == stats["loss"] and parity == stats["parity_errors"]
    assert 12 * ordinary <= len(rows)
    literal = ReceivedFourLift(rows, target)
    native = 0
    for decorated in (False, True):
        size, loss = native_scores(literal, word, decorated)
        assert loss == ordinary
        native += size
    return set(candidates), Counter(instances=1, charts=len(candidates), rows=len(rows), native=native)


def latin_table(side, xor_base, twist, seed, root_at_zero=False):
    rng = Random(seed)
    base = [((a, side+b, 2*side + (a ^ b if xor_base else (a+b) % side)), twist(a, b))
            for a, b in product(range(side), repeat=2)]
    occupied = set()

    def mark(group, rank, slots):
        if rank == group % 4 and rng.randrange(3) and occupied.isdisjoint(slots):
            occupied.update(slots)
            return True
        return False

    raw, error_rows = encoded_rows(base, rng.getrandbits(6*side), rng, mark)
    assert error_rows
    labels = list(range(1, 6*side + 1))
    rng.shuffle(labels)
    if root_at_zero:
        least = labels.index(1)
        labels[0], labels[least] = labels[least], labels[0]
    rows = [tuple(rng.sample([labels[abs(v)-1] * (1 if v > 0 else -1)
                              for v in row], 3)) for row in raw]
    rng.shuffle(rows)
    return rows, labels


def homogeneous_charts(side, xor_base, labels):
    # A shift by (h,b) in the table group of size 2*side works on all three
    # shores exactly when it is a nonzero involution. Conversely the partner
    # of one point in the first shore forces this same shift on both other shores.
    charts = set()
    for h, bit in product(range(side), range(2)):
        if (h, bit) == (0, 0) or (not xor_base and 2*h % side):
            continue
        pairs = []
        for shore, x, p in product(range(3), range(side), range(2)):
            y = x ^ h if xor_base else (x+h) % side
            first = labels[2*(shore*side + x) + p]
            second = labels[2*(shore*side + y) + (p ^ bit)]
            if first < second:
                pairs.append((first, second))
        charts.add(canonical(pairs))
    return charts


def pasch_controls():
    rows, target, _ = scrambled_rows(1, set(range(4)), 217)
    scopes = [tuple(map(abs, row)) for row in rows]
    expected = set()
    count = 0
    for pairs in pairings(list(range(1, 13))):
        count += 1
        if valid_partition(scopes, pairs):
            expected.add(canonical(pairs))
    found, totals = check_charts(rows, target, len(expected))
    assert found == expected and count == 10395
    totals["tested_partitions"] = count
    return totals


def run():
    totals = pasch_controls()
    for side, xor_base in ((2, True), (3, False), (6, False), (8, True), (16, True)):
        for seed in (1991, 2017):
            rows, labels = latin_table(side, xor_base, lambda a, b: 0, seed)
            expected = homogeneous_charts(side, xor_base, labels)
            assert len(expected) == (2*side-1 if xor_base else (3 if side % 2 == 0 else 1))
            found, counts = check_charts(rows, zip(labels[::2], labels[1::2]), len(expected))
            assert found == expected
            totals.update(counts)

    # A single twisted cell leaves the A0/A1 links unswitched. The proposed
    # shift by one passes the alternating-square check at that pair. The cell
    # (2,2) then violates pair closure on the global Latin table.
    rows, labels = latin_table(4, True, lambda a, b: int(a == b == 2), 2107, root_at_zero=True)
    pairs = list(zip(labels[::2], labels[1::2]))
    found, counts = check_charts(rows, pairs, 1)
    assert found == {canonical(pairs)}
    scopes = [tuple(map(abs, row)) for row in rows]
    scope_sets = set(map(frozenset, scopes))
    for a in (0, 1):
        favored = labels[2*a]
        for scope in scopes:
            if favored in scope:
                other_names = set(scope) - {favored}
                for v in other_names:
                    shifted = {labels[2*(a ^ 1)], labels[labels.index(v) ^ 2], *(other_names - {v})}
                    assert frozenset(shifted) in scope_sets
    fake = [(labels[i], labels[i ^ 2]) for i in range(24) if i < (i ^ 2)]
    assert not valid_partition(scopes, fake)
    totals.update(counts)
    # Deleting one row keeps every physical pair simple, while destroying all
    # possible quartet partitions. Duplicating a row violates linearity directly.
    assert not list(fiber_charts(rows[:-1]))
    try:
        list(fiber_charts([*rows, rows[0]]))
    except ValueError as error:
        assert "same pair" in str(error)
    else:
        raise AssertionError("duplicate physical pairs were accepted")
    return totals


if __name__ == "__main__":
    for name, count in run().items():
        print(name, count)
