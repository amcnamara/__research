"""Choose an old center on arbitrary degree-five signed scopes and price its common odd tables."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, local_word
from optimized_pivot_prices_for_odd_sat_characters import (
    ALPHA_HI, ALPHA_LO, price_error, quiet_fraction_at, reference_price,
)


LOG_THREE_LO = Fraction(1_584_962, 1_000_000)
LOG_THREE_HI = Fraction(1_584_963, 1_000_000)


def incompatible_counts(rows, word):
    rows = tuple(rows)
    chart = SharedRightCharacters(rows, word)
    if chart.word != word:
        raise ValueError("price the old center after its required affine repairs")
    counts = Counter(tuple(sorted(map(abs, row))) for row in rows)
    simple = multiple = 0
    for scope, allowed in chart.allowed.items():
        if local_word(scope, word) not in allowed:
            if len(allowed) == 7:
                simple += counts[scope]
            else:
                multiple += counts[scope]
    return simple, multiple


def quarter_scope_word(rows):
    """Keep at most one quarter of the old clause occurrences on incompatible scopes."""
    rows = tuple(rows)
    model = SharedRightCharacters(rows)
    weights = Counter(tuple(sorted(map(abs, row))) for row in rows)
    terms = {}
    for scope, allowed in model.allowed.items():
        if len(allowed) > 5:
            continue
        if len(allowed) == 5:
            base = min(point for point in allowed if point ^ 7 in allowed)
            coin = scope[0]
        else:
            base = min(allowed)
            coin = None
        for j, site in enumerate(scope):
            if site in terms:
                raise ValueError("two protected ternary scopes share an old site")
            terms[site] = coin, (base >> j) & 1
    for site in model.word:
        terms.setdefault(site, (site, 0))

    by_coin = defaultdict(list)
    for scope, allowed in model.allowed.items():
        if len(allowed) <= 5:
            continue
        coins = sorted({terms[v][0] for v in scope if terms[v][0] is not None})
        atoms = []
        for assignment in product((0, 1), repeat=len(coins)):
            test = dict(zip(coins, assignment))
            point = sum((test.get(terms[v][0], 0) ^ terms[v][1]) << j for j, v in enumerate(scope))
            atoms.append((test, weights[scope]*int(point not in allowed)))
        for coin in coins:
            by_coin[coin].append(atoms)

    chosen = {}
    for coin in sorted({c for c, _ in terms.values() if c is not None}):
        prices = []
        for bit in (0, 1):
            chosen[coin] = bit
            cost = Fraction()
            for atoms in by_coin[coin]:
                live = [w for test, w in atoms if all(chosen.get(c, b) == b for c, b in test.items())]
                cost += Fraction(sum(live), len(live))
            prices.append(cost)
        chosen[coin] = int(prices[1] < prices[0])
    result = {v: chosen.get(c, 0) ^ b for v, (c, b) in terms.items()}
    paid = sum(weights[s] for s, allowed in model.allowed.items() if local_word(s, result) not in allowed)
    if 4*paid > len(rows):
        raise ArithmeticError("the returned center exceeded one quarter of the old occurrences")
    return result


def mixed_price_interval(simple, multiple, *, epsilon=Fraction(1, 2**40), acquired=True):
    """Price mean counts u*v_s and u*v_m on finely coupled complete signed banks."""
    a = simple+multiple
    if min(simple, multiple) < 0 or a <= 0:
        raise ValueError("supply nonnegative, nonzero total mean incompatible counts")
    low_quiet = quiet_fraction_at(ALPHA_HI*simple+LOG_THREE_HI*multiple)
    high_quiet = quiet_fraction_at(ALPHA_LO*simple+LOG_THREE_LO*multiple)
    error = price_error(a, a, log_upper=LOG_THREE_HI, epsilon=epsilon, acquired=acquired)
    return reference_price(high_quiet)-error, reference_price(low_quiet)+error


def equally_incompatible_cycles(parts, bad_doubles, *, multiple):
    """Switch one old literal per chosen double while retaining every unsigned incidence."""
    if parts < 5 or not 0 <= bad_doubles <= 2*parts:
        raise ValueError("choose at least five sites per part and attainable double scopes")
    rows = []
    for j in range(3):
        for i in range(parts):
            a, b, c = i+1, parts+(i+j) % parts+1, 2*parts+(i+2*j) % parts+1
            if j == 2:
                rows.append((a, b, -c))
            elif j*parts+i < bad_doubles:
                rows.extend(((a, b, c), (-a if multiple else a, b, c)))
            else:
                rows.extend(((-a, b, c), (a, -b, c)))
    return rows
