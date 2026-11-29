"""Exact controls for two input-derived words on cubic two- and three-clause scopes."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_original_multiplicities_in_anonymous_folded_banks import cubic_rules, weighted_fixture
from check_original_sat_bits_in_repeated_bank_signatures import native_samples
from css_regular_recognition import linear_solve
from grouped_tree_selection import rank
from independent_separating_parities_for_two_scope_sat import (
    best_component_words, matching_word, minimize_cycle, separating_parities, two_scope_word,
)


def received_counts(rules):
    return Counter(tuple((v+1)*(-1 if h >> k & 1 else 1) for k, v in enumerate(scope))
                   for scope, holes in rules for h in holes)


def failed(word, rules):
    return sum(len(holes) for scope, holes in rules
               if sum(word[v+1] << k for k, v in enumerate(scope)) in holes)


def local_sets():
    table = Counter()
    for size in (1, 2, 3):
        for holes in combinations(range(8), size):
            menu = separating_parities(holes)
            for mask, rhs in menu:
                assert all((mask & h).bit_count() % 2 != rhs for h in holes)
            table[size, max(mask.bit_count() for mask, _ in menu)] += 1
    assert table[3, 1] == table[3, 2] == 24 and table[3, 3] == 8
    return dict(sorted(table.items()))


def rank_profile(lows, highs):
    def embed(scope, mask):
        return sum(1 << v for j, v in enumerate(scope) if mask >> j & 1)
    bad = [len({i for v in low for i, high in enumerate(highs) if v in high}) < 3 for low in lows]
    low_menus = [[()] + [tuple(embed(s, p) for p in range(1, 8) if not (p & d).bit_count() % 2)
                         for d in range(1, 8)] for s in lows]
    high_menus = [[0] + [embed(s, m) for m in range(1, 8)] for s in highs]
    cases = deficient = worst = 0
    for choices in product(*low_menus):
        low = [p for group in choices for p in group[:2]]
        l = sum(bool(group) for group in choices)
        b = sum(bool(group) and exception for group, exception in zip(choices, bad))
        for selected in product(*high_menus):
            rows = [v for v in selected if v]
            h1 = sum(v.bit_count() == 1 for v in rows)
            missing = l+len(rows)-rank(low+rows)
            assert missing <= (h1+b)//2
            deficient += missing > 0
            worst = max(worst, missing)
            cases += 1
    return cases, deficient, worst


def cycle_prices():
    rng = Random(225143)
    checked = 0
    for n in range(2, 9):
        for _ in range(50):
            steps = [(i, (i+1) % n, {p: rng.randrange(4) for p in product(range(2), repeat=2)})
                     for i in range(n)]
            minimum, word = minimize_cycle(steps)
            def price(x):
                return sum(c[x[a], x[b]] for a, b, c in steps)
            assert price(word) == minimum == min(price(w) for w in product(range(2), repeat=n))
            checked += 1 << n
    return checked


def obstructions():
    base = cubic_rules()
    cycle = [(s, list(h)) for s, h in base]
    cycle[0] = cycle[0][0], [1, 6]
    cycle[1] = cycle[1][0], [0, 7]
    for j in (3, 4):
        cycle[j] = cycle[j][0], [0, 3, 4]
    pinned = []
    for j in (0, 1, 3, 4):
        scope, holes = cycle[j]
        rhs = dict(separating_parities(holes))[3]
        pinned.append(((1 << scope[0]) | (1 << scope[1]), rhs))
    assert linear_solve(pinned) is None
    assert not two_scope_word(received_counts(cycle)).repair_incidence
    outcomes = []
    for unary in (2, 3):
        rules = list(cycle)
        rules[0] = rules[0][0], [0, 4] if unary == 2 else [0, 7]
        for j in range(3, 3+unary):
            rules[j] = rules[j][0], [1, 3, 5]
        counts = received_counts(rules)
        parity = two_scope_word(counts)
        word, cost, bad = matching_word(counts)
        assert parity.unary_high == unary and len(parity.omitted) == 1
        assert failed(word, rules) == cost == 0
        outcomes.append((unary, len(parity.omitted), bad, cost))
    return outcomes


def tori(side, unary):
    def edge(i, j, t):
        return 3*((i % side)*side+j % side)+t
    rules = []
    for i, j in product(range(side), repeat=2):
        s = i+2*j & 7
        rules.append((tuple(edge(i, j, t) for t in range(3)), [s, s ^ 7]))
        holes = (1, 3, 5) if unary else (0, 3, 5)
        rules.append(((edge(i, j, 0), edge(i-1, j, 1), edge(i, j-1, 2)), [s ^ h for h in holes]))
    word, cost, bad = matching_word(received_counts(rules))
    assert failed(word, rules) == cost == bad == 0
    return len(word), len(rules), sum(len(h) for _, h in rules)


def real_words():
    rules = cubic_rules()
    counts, _, spelling, sizes = weighted_fixture(rules)
    first = two_scope_word(counts)
    second, prices = best_component_words(counts)
    assert not first.omitted and len(prices) == 2 and not any(c for c, _ in prices)
    results = []
    for w, depth, factors in ((first.word, 7, 280), (second, 16, 896)):
        original = {old: w[v] ^ flip for v, (old, flip) in spelling.items()}
        results.append(native_samples(rules, original, 9, depth, factors))
    return sizes, results


if __name__ == "__main__":
    print("Separating parities classified on all local hole sets", local_sets())
    lows = [tuple(range(i, i+3)) for i in (0, 3, 6)]
    print("Subset rank profiles including unary rows on simple and repeated adjacencies",
          rank_profile(lows, [(j, j+3, j+6) for j in range(3)]),
          rank_profile(lows, [(0, 1, 8), (2, 3, 4), (5, 6, 7)]))
    print("Exhaustive residual cycle assignments and signed rank obstructions", cycle_prices(), obstructions())
    print("Constructed square-grid minors with positive q-Horn deletion density",
          [tori(side, unary) for side, unary in ((3, False), (7, True), (17, False))])
    print("Anonymous counts, two independent raw constructions and both native scores", real_words())
