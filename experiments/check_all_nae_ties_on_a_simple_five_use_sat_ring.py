"""Return and rescore exact NAE ties, signed majority and its one-round repair."""

from collections import Counter, defaultdict
from itertools import combinations, product

from check_best_nae_optima_on_satisfiable_five_use_sat import (
    check_incidence, joint_census, majority_word, native_scores, reindex,
)
from check_sat_loss_at_five_row_junctions import literal_masks, loss


CELL = ((3, -5, 8), (-1, -4, -7), (2, -6, -9),
        (-5, -7, -8), (-3, 6, 9), (1, -2, -4),
        (-1, 4, 8), (6, 7, -9), (2, 3, 5),
        (-4, -6, 7), (1, -3, 8), (2, -5, 9),
        (4, -6, -8), (2, -7, -9), (1, 3, 5))


def source(cells):
    rows = []
    for j in range(cells):
        for index, local in enumerate(CELL):
            row = [(1 if lit > 0 else -1) * (9*j + abs(lit)) for lit in local]
            if index == 5:
                row[0] = 9*((j+1) % cells) + 1
            rows.append(tuple(row))
    return rows


def parallel_majority_repair(rows):
    """Use only the signed input. Score every single flip at the same majority word."""
    word = majority_word(rows)
    gains = Counter()
    for row in rows:
        true = [lit for lit in row if ((word >> (abs(lit)-1)) & 1) == (lit > 0)]
        if not true:
            gains.update(map(abs, row))
        elif len(true) == 1:
            gains[abs(true[0])] -= 1
    changed = sum(1 << (name-1) for name, gain in gains.items() if gain > 0)
    return word ^ changed


def boundary_check():
    rows = list(CELL)
    rows[5] = (10, -2, -4)
    masks = literal_masks(rows)
    tables = defaultdict(Counter)
    for word in range(1024):
        price = loss(masks, word)
        opposite = loss(masks, word ^ 1023)
        tables[word & 1, word >> 9][price + opposite, price, opposite] += 1
    for boundary, table in sorted(tables.items()):
        bottom = min(h for h, _, _ in table)
        assert bottom == 2
        assert {p: n for p, n in table.items() if p[0] == bottom} == {
            (2, 1, 1): 17 if boundary[0] == boundary[1] else 22}
        print("boundary", boundary, "best NAE / OR / opposite", (2, 1, 1),
              "count", table[2, 1, 1])


def ring_checks(cells):
    rows = source(cells)
    check_incidence(rows, cells)
    scopes = [tuple(sorted(map(abs, row))) for row in rows]
    assert len(set(scopes)) == len(rows)
    assert max(Counter(p for t in scopes for p in combinations(t, 2)).values()) == 3
    for layer in range(5):
        layer_names = [v for j in range(cells) for t in scopes[15*j+3*layer:15*j+3*layer+3]
                       for v in t]
        assert sorted(layer_names) == list(range(1, 9*cells+1))
    switched, transport = reindex(rows, 525160 + cells)
    signed_degree = Counter(x for row in switched for x in row)
    assert all(signed_degree[i] and signed_degree[-i] for i in range(1, 9*cells+1))
    masks = literal_masks(switched)
    universe = (1 << (9*cells)) - 1
    if cells <= 2:
        table = joint_census(switched, 9*cells)
        assert min(table)[0] == 2*cells
        assert {p: n for p, n in table.items() if p[0] == 2*cells} == {
            (2*cells, cells, cells): 39**cells + (-5)**cells}
        if cells == 1:
            assert {p[0]: n for p, n in table.items() if p[1] == 0} == {3: 10, 4: 1}
        print("complete optimizers", cells, table[2*cells, cells, cells])

    for extra in range(cells+1):
        # Both words have site 1 zero. Adjacent emissions therefore agree.
        raw = sum((146 if i < extra else 98) << (9*i) for i in range(cells))
        word = transport(raw)
        assert loss(masks, word) == cells-extra
        assert loss(masks, word) + loss(masks, word ^ universe) == 2*cells+extra
    best = transport(sum(98 << (9*i) for i in range(cells)))
    majority = majority_word(switched)
    repaired = parallel_majority_repair(switched)
    assert (majority ^ repaired).bit_count() == cells
    strict_extra = cells // 16 + 1
    first_pass = transport(sum((146 if i < strict_extra else 98) << (9*i)
                               for i in range(cells)))
    words = {"best tie": (best, cells), "reversed tie": (best ^ universe, cells),
             "majority": (majority, cells), "reversed majority": (majority ^ universe, 3*cells),
             "first pass": (first_pass, cells-strict_extra), "parallel repair": (repaired, 0)}
    native_scores(switched, words, cells)


if __name__ == "__main__":
    boundary_check()
    for size in (1, 2, 3, 16, 64):
        ring_checks(size)
