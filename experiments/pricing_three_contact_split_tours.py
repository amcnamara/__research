"""Exact checks of compensated unary prices and pair penalties on split tours."""

from itertools import combinations, product


LINES = tuple(triple for triple in combinations(range(7), 3)
              if (triple[0] + 1) ^ (triple[1] + 1) == triple[2] + 1)
INCIDENT = tuple(tuple(i for i, row in enumerate(LINES) if site in row) for site in range(7))
LINE_MASKS = tuple(sum(1 << site for site in row) for row in LINES)


def split_inputs(paired, unequal, line, singleton_lines):
    """Positive bits after changing designated singletons on marked sites."""
    mask = 0
    for site in LINES[line]:
        value = (paired >> site) & 1
        if singleton_lines[site] == line:
            value ^= (unequal >> site) & 1
        if value:
            mask |= 1 << site
    return mask


def core_completion(paired, unequal, singleton_lines):
    """Independently optimize each private fourth site by counting its four faces."""
    private = []
    faces = 0
    for i in range(len(LINES)):
        positives = split_inputs(paired, unequal, i, singleton_lines).bit_count()
        costs = [(positives + sign - 2) ** 2 for sign in (0, 1)]
        bit = int(costs[1] < costs[0])
        faces += costs[bit]
        private.append(bit)
    return faces, private


def one_mismatch(singleton_lines, site):
    line = singleton_lines[site]
    return LINE_MASKS[line], 1 << site


def fano_templates():
    assert len(LINES) == 7 and all(len(family) == 3 for family in INCIDENT)
    assert all(len(set(left) & set(right)) == 1 for left, right in combinations(LINES, 2))
    reference = tuple(rows[0] for rows in INCIDENT)
    assert min(core_completion(word, 0, reference)[0] for word in range(128)) == 1
    witnesses = 0
    for singleton_lines in product(*INCIDENT):
        for site in range(7):
            paired, unequal = one_mismatch(singleton_lines, site)
            for word in (paired, paired ^ 127):
                assert core_completion(word, unequal, singleton_lines)[0] == 0
                signed_defect = [2 * (((word >> j) & 1) - (((word ^ unequal) >> j) & 1))
                                 for j in range(7)]
                assert sum(abs(value) for value in signed_defect) == abs(signed_defect[site]) == 2
                witnesses += 1
    print(f"Fano: 128 physical public words, minimum 1; 2187 pairings, {witnesses} one-site witnesses.")


def exact_core_prices():
    singleton_lines = tuple(rows[j % 3] for j, rows in enumerate(INCIDENT))
    fields = [(0,) * 7, (1, 0, 0, 0, 0, 0, 0), (1, -2, 3, -1, 0, 1, -2)]
    # Disagreement penalties in half units, including one unpriced site.
    prices = [(1,) * 7, (2,) * 7, (6,) * 7, (3, 2, 6, 0, 1, 8, 2)]
    unary_best = [1000] * len(fields)
    pair_best = [1000] * len(prices)
    native_best = 1000
    for paired in range(128):
        for unequal in range(128):
            loss, _ = core_completion(paired, unequal, singleton_lines)
            mismatches = [j for j in range(7) if unequal & (1 << j)]
            if not mismatches:
                native_best = min(native_best, loss)
            for i, field in enumerate(fields):
                value = loss + sum(field[j] * (4 * ((paired >> j) & 1) - 2) for j in mismatches)
                unary_best[i] = min(unary_best[i], value)
            for i, penalties in enumerate(prices):
                value = 2 * loss + sum(penalties[j] for j in mismatches)
                pair_best[i] = min(pair_best[i], value)
    assert native_best == 1 and unary_best[0] == 0
    assert all(best <= -2 * max(map(abs, field)) for best, field in zip(unary_best, fields))
    assert pair_best == [min(2, min(row)) for row in prices]
    print(f"All 16384 split words: unary minima {unary_best}; pair minima in half units {pair_best}.")


def connected_curve():
    prices = [(1,) * 7, (4,) * 7, (2, 2, 0, 3, 1, 3, 4), (6,) * 7]
    previous_bridge = None
    actual = 0
    for i, penalties in enumerate(prices):
        template = tuple(rows[(i + j) % 3] for j, rows in enumerate(INCIDENT))
        if min(penalties) < 2:
            paired, unequal = one_mismatch(template, penalties.index(min(penalties)))
        else:
            paired, unequal = LINE_MASKS[0], 0
        loss, private = core_completion(paired, unequal, template)
        if private[0] != previous_bridge and previous_bridge is not None:
            paired ^= 127
            private = [1 - bit for bit in private]
        assert previous_bridge is None or previous_bridge == private[0]
        previous_bridge = private[1]
        recount = sum((split_inputs(paired, unequal, j, template).bit_count() + private[j] - 2) ** 2
                      for j in range(7))
        assert recount == loss
        actual += 2 * recount + sum(value for j, value in enumerate(penalties) if unequal & (1 << j))
    assert actual == sum(min(2, min(penalties)) for penalties in prices) == 5
    print("Four connected Fano cores, 112 faces: heterogeneous penalized cost 5/2.")


def quarter_loss_control():
    n = 5
    rows = [(i, n + (i + j) % n, 2 * n + (i + 2 * j) % n) for i in range(n) for j in range(3)]
    singles = [row[index % 3] for index, row in enumerate(rows)]
    assert sorted(singles) == list(range(3 * n))
    for misleading in (False, True):
        relaxed = rounded = 0
        for row, single in zip(rows, singles):
            paired = [int(misleading or site >= n) for site in row]
            split = [value ^ int(misleading and site == single) for site, value in zip(row, paired)]
            relaxed += min((sum(split) + b - 2) ** 2 for b in (0, 1))
            rounded += min((sum(paired) + b - 2) ** 2 for b in (0, 1))
        assert relaxed == 0 and rounded == (len(rows) if misleading else 0)
    print("Connected 60-face YES: two perfect split words give completion losses 0 and 15.")


if __name__ == "__main__":
    fano_templates()
    exact_core_prices()
    connected_curve()
    quarter_loss_control()
