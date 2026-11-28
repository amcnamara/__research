"""Small exhaustive F3 checks for filling zeros on cubic four-site blocks."""

from collections import Counter
from itertools import combinations, product
from math import comb

from cubic_monotone_four_site_sat_gap import EDGES


TERNARY = (-1, 0, 1)


def native_cost(rows, full):
    return sum(sum(full[i] for i in row) ** 2 // 4 for row in rows)


def majority_fill(rows, word):
    votes = [0] * len(word)
    budget = Counter()
    for row in rows:
        zero = [i for i in row if word[i] == 0]
        total = sum(word[i] for i in row)
        assert total % 3 == 0
        if len(zero) == 1:
            assert abs(total) == 3
            votes[zero[0]] -= total // 3
            budget[zero[0]] += 1
        else:
            assert len(zero) in (0, 2, 4) and total == 0
    full = [x or (1 if votes[i] >= 0 else -1) for i, x in enumerate(word)]
    charged = sum(3 + 3 * (budget[i] // 2) for i, x in enumerate(word) if x == 0)
    assert native_cost(rows, full) <= charged <= 6 * word.count(0)
    return full


def points_and_lines():
    # The 12 line-sites of AG(2,3) meet in nine four-site blocks at its points.
    points = list(product(range(3), repeat=2))
    lines = [{(x, (d * x + b) % 3) for x in range(3)} for d in range(3) for b in range(3)]
    lines.extend({(b, y) for y in range(3)} for b in range(3))
    rows = [tuple(i for i, line in enumerate(lines) if pt in line) for pt in points]
    assert all(len(row) == 4 for row in rows)
    assert all(len(set(a) & set(b)) <= 1 for a, b in combinations(rows, 2))
    assert all(sum(i in row for row in rows) == 3 for i in range(12))
    return rows


def check_cubic_words():
    rows = points_and_lines()
    code = []
    zero_counts = Counter()
    sharp = (-1, -1, 0, -1, 1, 1, 1, -1, 1, 1, 1, -1)
    sharp_costs = []
    for word in product(TERNARY, repeat=12):
        if any(sum(word[i] for i in row) % 3 for row in rows):
            continue
        code.append(word)
        zeros = [i for i, x in enumerate(word) if x == 0]
        zero_counts[len(zeros)] += 1
        rounded = majority_fill(rows, word)
        best = 4 * len(rows)
        for fill in product((-1, 1), repeat=len(zeros)):
            full = list(word)
            for i, sign in zip(zeros, fill):
                full[i] = sign
            cost = native_cost(rows, full)
            best = min(best, cost)
            if word == sharp:
                sharp_costs.append(cost)
        assert best <= native_cost(rows, rounded) <= 6 * len(zeros)
    assert len(code) == 729 and zero_counts[0] == 6 and zero_counts[1] == 72
    assert sharp_costs == [6, 9]
    info = (0, 1, 2, 3, 4, 6)
    assert len({tuple(w[i] for i in info) for w in code}) == len(code) == 3 ** len(info)
    for r in range(len(info) + 1):
        bound = sum(comb(len(info), j) * 2 ** (len(info) - j) for j in range(r + 1))
        assert sum(sum(w[i] == 0 for i in info) <= r for w in code) == bound
        assert sum(zero_counts[j] for j in range(r + 1)) <= bound
    print("729 cubic codewords; all fillings compared, 6 full-support words, "
          "72 one-zero words, sharp witness costs 6 and 9; six information coordinates.")


def check_ports():
    internal = [tuple(i for i, edge in enumerate(EDGES) if v in edge) for v in range(5)]
    tables = {}
    # Eliminate the two ports at degree-three endpoints. Check the three other rows first.
    for edges in product(TERNARY, repeat=len(EDGES)):
        if any(sum(edges[i] for i in internal[v]) % 3 for v in (2, 3, 4)):
            continue
        ports = tuple((1 - sum(edges[i] for i in internal[v])) % 3 - 1 for v in (0, 1))
        tables.setdefault(ports, [Counter() for _ in range(5)])
        for v, incidence in enumerate(internal):
            row = ((ports[v],) if v < 2 else ()) + tuple(edges[i] for i in incidence)
            assert sum(row) % 3 == 0
            tables[ports][v][row] += 1
    hyperplane = {w for w in product(TERNARY, repeat=4) if sum(w) % 3 == 0}
    assert len(tables) == 9 and len(hyperplane) == 27
    local_counts = 0
    for ports, rows in tables.items():
        for v, observed in enumerate(rows):
            wanted = {w for w in hyperplane if v >= 2 or w[0] == ports[v]}
            assert set(observed) == wanted
            assert sum(observed.values()) == 81
            assert set(observed.values()) == {81 // len(wanted)}
            local_counts += len(wanted)
    assert local_counts == 891
    center_count = 0
    for u, v in product(TERNARY, repeat=2):
        for a, ap, b, bp in hyperplane:
            # Given these six values the four private E interiors form a direct product.
            interfaces = ((u, a), (a, ap), (v, b), (b, bp))
            assert all(sum(tables[p][0].values()) == 81 for p in interfaces)
            center_count += 1
    assert center_count == 243
    print("Equality: 9 port pairs, 81 extensions each, 891 allowed port/row tuples. "
          "Opposition: 243 port/center tuples each have 81^4 extensions.")


if __name__ == "__main__":
    check_cubic_words()
    check_ports()
