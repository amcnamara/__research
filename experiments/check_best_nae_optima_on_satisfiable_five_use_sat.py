"""Compare every exact NAE optimum with the original signed OR score."""

from collections import Counter
from itertools import product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def source(cells):
    """Return indexed signed triples. All names have exactly five occurrences."""
    rows = []
    for cell in range(cells):
        start = 9 * cell + 1
        for head in range(start, start + 9, 3):
            for s, t in product((1, -1), repeat=2):
                rows.append((-head, s * (head + 1), t * (head + 2)))
        next_start = 9 * ((cell + 1) % cells) + 1
        rows.extend(((-start, -(start + 3), -(start + 6)),
                     (start + 1, -(start + 4), -(next_start + 7)),
                     (start + 2, -(start + 5), -(start + 8))))
    return rows


def check_incidence(rows, cells):
    degree = Counter(abs(lit) for row in rows for lit in row)
    assert degree == dict.fromkeys(range(1, 9 * cells + 1), 5)
    assert len(set(tuple(sorted(row)) for row in rows)) == len(rows) == 15 * cells
    neighbors = {site: set() for site in degree}
    for row in rows:
        scope = set(map(abs, row))
        assert len(scope) == 3
        for site in scope:
            neighbors[site].update(scope)
    seen = set()
    stack = [1]
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend(neighbors[v] - seen)
    assert len(seen) == len(degree)


def reindex(rows, seed):
    rng = Random(seed)
    n = max(abs(lit) for row in rows for lit in row)
    image = list(range(1, n + 1))
    rng.shuffle(image)
    signs = [rng.choice((-1, 1)) for _ in image]
    result = []
    for row in rows:
        moved = [image[abs(lit)-1] * signs[abs(lit)-1] * (1 if lit > 0 else -1)
                 for lit in row]
        rng.shuffle(moved)
        result.append(tuple(moved))
    rng.shuffle(result)

    def transport(word):
        return sum((((word >> i) & 1) ^ (signs[i] < 0)) << (name-1)
                   for i, name in enumerate(image))
    return result, transport


def joint_census(rows, n):
    masks = literal_masks(rows)
    universe = (1 << n) - 1
    counts = Counter()
    for word in range(1 << n):
        original = loss(masks, word)
        opposite = loss(masks, universe ^ word)
        counts[original + opposite, original, opposite] += 1
    return counts


def extremal_word(cells, extra):
    # Set one head in each remaining cell. The signed tail triples pass NAE at zero.
    return sum(1 << (9 * cell) for cell in range(extra, cells))


def majority_word(rows):
    balances = Counter()
    for row in rows:
        for lit in row:
            balances[abs(lit)] += 1 if lit > 0 else -1
    return sum(1 << (i-1) for i, balance in balances.items() if balance > 0)


def assert_census(rows, cells):
    census = joint_census(rows, 9 * cells)
    assert min(a for _, a, _ in census) == 0
    assert min(h for h, _, _ in census) == 3 * cells
    tied = {(a, b): count for (h, a, b), count in census.items() if h == 3 * cells}
    expected = {(cells+s, 2*cells-s): 108**cells * comb(cells, s)
                for s in range(cells + 1)}
    assert tied == expected and sum(tied.values()) == 216**cells
    assert all(h+a >= 4*cells for h, a, _ in census)
    for extra in range(cells + 1):
        assert any(h == 3*cells+extra and a == cells-extra for h, a, _ in census)
    return sorted(tied.items())


def native_scores(rows, words, cells):
    original = literal_masks(rows)
    for decorated in (False, True):
        _, sites, blocks = print_native(rows, decorated)
        physical = literal_masks(cl for block in blocks for cl in block)
        assert len(physical) == (25 if decorated else 19) * len(rows)
        scores = {}
        for name, (word, expected) in words.items():
            assert loss(original, word) == expected
            for anchor in (0, 1):
                complete = lift_word(rows, word, decorated, anchor, False)
                assert complete.bit_length() <= sites
                assert loss(physical, complete) == expected
            scores[name] = expected
        print("cells", cells, "decorated", decorated, "rows", len(physical),
              "named bits", sites, "absolute scores", scores, flush=True)


def main():
    for cells in (1, 2, 3, 16, 64):
        rows = source(cells)
        check_incidence(rows, cells)
        switched, transport = reindex(rows, 525100 + cells)
        check_incidence(switched, cells)
        if cells <= 2:
            table = assert_census(switched, cells)
            assert table == assert_census(rows, cells)
            print("exact tied OR/complement census", cells, table, flush=True)
        masks = literal_masks(switched)
        universe = (1 << (9*cells)) - 1
        for extra in range(cells + 1):
            word = transport(extremal_word(cells, extra))
            a = loss(masks, word)
            assert a == cells-extra
            assert a + loss(masks, universe ^ word) == 3*cells + extra
        strict_extra = cells // 16 + 1
        assert 16*(cells-strict_extra) < len(rows) <= 16*(cells-strict_extra+1)
        best = transport(extremal_word(cells, 0))
        words = {"best tie": (best, cells), "complement": (best ^ universe, 2*cells),
                 "first strict pass": (transport(extremal_word(cells, strict_extra)),
                                       cells-strict_extra),
                 "received majority": (majority_word(switched), 0)}
        native_scores(switched, words, cells)


if __name__ == "__main__":
    main()
