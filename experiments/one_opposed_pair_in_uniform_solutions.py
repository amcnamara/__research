"""Check a likely pair pin on actual uniform NAE words and its linear incidence lift."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

from always_colorable_four_sign_readout import controlled
from three_site_marginals_and_four_site_color_readout import (
    loss, make_formula, proper_assignments, word_atoms,
)


# The twelve oriented lines of the rigid nine-site equality block. The first
# site is the negated literal. Independently check all its words below.
LINES = ((0, 1, 2), (0, 3, 6), (0, 4, 8), (0, 5, 7),
         (1, 3, 8), (4, 1, 7), (6, 1, 5), (3, 2, 7),
         (2, 4, 6), (8, 2, 5), (5, 3, 4), (7, 6, 8))


def linear_lift(rows):
    old_site = []
    copies = defaultdict(list)
    lifted = []

    def fresh(v):
        old_site.append(v)
        return len(old_site) - 1

    for row in rows:
        work = []
        for v, sign in row:
            i = fresh(v)
            copies[v].append(i)
            work.append((i, sign))
        lifted.append(work)
    for v, sites in copies.items():
        links = list(zip(sites, sites[1:])) if len(sites) > 1 else [(sites[0],)]
        for link in links:
            ports = list(link) + [fresh(v) for _ in range(9 - len(link))]
            lifted.extend(((ports[i], 1), (ports[j], 0), (ports[k], 0))
                          for i, j, k in LINES)
    degrees = Counter(v for row in lifted for v, _ in row)
    assert set(degrees.values()) <= {4, 5, 9}
    pairs = [tuple(sorted((a[0], b[0]))) for row in lifted for a, b in combinations(row, 2)]
    assert len(set(pairs)) == len(pairs)
    return old_site, lifted


def oppose(word, sites):
    i, j = sites
    return ((word >> i) ^ (word >> j)) & 1


def check_pair_law(n, edges, u, v):
    rows, _ = make_formula(n, edges)
    words = word_atoms(n, edges)
    colors = proper_assignments(n, edges)
    q = Fraction(sum(c[u] == c[v] for c in colors), len(colors))
    pairs = [(4 * t, 4 * t + 1) for t in (u, v)]
    events = [tuple(oppose(w, pair) for pair in pairs) for w in words]
    counts = Counter(events)
    pin_size = sum(count for (a, _), count in counts.items() if a)
    assert Fraction(pin_size, len(words)) == Fraction(2, 3)
    assert Fraction(counts[1, 1], pin_size) == (1 + q) / 2
    for i, j in combinations(range(3), 2):
        assert 3 * sum(oppose(w, (4*u+i, 4*u+j)) for w in words) == 2 * len(words)

    old_site, lifted = linear_lift(rows)
    for w in (words[0], next(w for w in words if oppose(w, pairs[0]))):
        lifted_word = sum(((w >> v) & 1) << i for i, v in enumerate(old_site))
        assert loss(lifted_word, lifted) == 0
    return len(words), (1 + q) / 2


def check_probability_bounds():
    checks = 0
    for counts in product(range(6), repeat=4):
        n00, n01, n10, n11 = counts
        n = sum(counts)
        if not n or 3 * (n10 + n11) < 2 * n:
            continue
        a, b = Fraction(n10 + n11, n), Fraction(n01 + n11, n)
        lower, upper = max(0, (a+b-1)/a), min(1, b/a)
        conditional = Fraction(n11, n10 + n11)
        assert lower <= conditional <= upper
        assert abs(conditional - (lower + upper)/2) <= Fraction(1, 4)
        checks += 1
    return checks


if __name__ == "__main__":
    rigid = [((i, 1), (j, 0), (k, 0)) for i, j, k in LINES]
    assert [w for w in range(512) if not loss(w, rigid)] == [0, 511]
    first = check_pair_law(2, [(0, 1)], 0, 1)
    second = check_pair_law(3, [(0, 1), (1, 2)], 0, 2)
    assert first[1] == Fraction(1, 2) and second[1] == Fraction(3, 4)
    for switch, expected in ((1, Fraction(9, 10)), (-1, Fraction(1, 2))):
        q, quartet, _, _ = controlled(switch)
        assert (1 + q)/2 == expected
        assert (1 + q)/2 == (5 + 3*quartet)/8
    print(f"{first[0] + second[0]} actual perfect words, two linear lifts and 512 rigid words.")
    print(f"{check_probability_bounds()} four-cell tables; flag fixture conditionals 9/10 and 1/2.")
