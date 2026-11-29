"""Approximate weighted q-Horn clause deletion and score the induced folded native word."""

from collections import defaultdict
from itertools import combinations, product

from identifying_left_queries_from_opposite_folded_banks import NativeQueryBanks
from quadratic_horn_weights_on_signed_pivot_clauses import literal_weight, pair_orientation, qhorn_word
from recovering_original_clauses_from_repeated_query_evaluations import marked_relations, recover_original
from removing_copy_indices_from_complete_signed_stars import components


def chart_price(rows, weights, prices):
    return sum(c for row, c in zip(rows, prices) if sum(literal_weight(l, weights) for l in row) > 2)


def grouped(rows):
    scopes = defaultdict(set)
    for row in rows:
        ordered = sorted(row, key=abs)
        scopes[tuple(map(abs, ordered))].add(sum((l < 0) << k for k, l in enumerate(ordered)))
    return scopes


def local_cost_bound(rows, prices):
    scopes = defaultdict(list)
    for row, price in zip(rows, prices):
        scopes[tuple(sorted(map(abs, row)))].append((row, price))
    result = 0
    for names, contents in scopes.items():
        rules, costs = zip(*contents)
        result += min(chart_price(rules, dict(zip(names, weights)), costs) for weights in product(range(3), repeat=len(names)))
    return result


def rounded_chart(rows, prices, values, scale):
    # All midpoint comparisons are integral at scale 6*scale.
    cuts = {2*scale, 3*scale}
    cuts.update(6*min(x, scale-x) for x in values.values() if 3*min(x, scale-x) > scale)
    ordered = sorted(cuts)
    best = None
    for low, high in zip(ordered, ordered[1:]):
        weights = {}
        for v, x in values.items():
            if 12*x < low+high:
                weights[v] = 0
            elif 12*(scale-x) < low+high:
                weights[v] = 2
            else:
                weights[v] = 1
        cost = chart_price(rows, weights, prices)
        if best is None or cost < best[0]:
            best = cost, weights
    return best


def fractional_price(rows, prices, values, scale):
    """Twice-scaled fractional price and twice a supporting slope at these literal weights."""
    slope = dict.fromkeys(values, 0)
    score = 0
    for row, price in zip(rows, prices):
        terms = sorted(((values[abs(l)] if l > 0 else scale-values[abs(l)], l) for l in row), reverse=True)
        pair = 2*(terms[0][0]+terms[1][0]-scale)
        triple = sum(x for x, _ in terms)-scale
        amount = max(0, pair, triple)
        score += price*amount
        if amount:
            chosen, multiplier = (terms[:2], 2) if amount == pair else (terms, 1)
            for _, l in chosen:
                slope[abs(l)] += multiplier*price*(1 if l > 0 else -1)
    return score, slope


def approximate_chart(rows, prices):
    """Integer six-approximation with a bounded projected-subgradient fallback."""
    rows, prices = tuple(rows), tuple(prices)
    if len(rows) != len(prices) or any(len({abs(v) for v in row}) != 3 or len(row) != 3 for row in rows):
        raise ValueError("expected proper ternary rows with matching deletion prices")
    if any(type(x) is not int or x < 1 for x in prices):
        raise ValueError("expected positive integer deletion prices")
    incidence = defaultdict(int)
    for row, price in zip(rows, prices):
        for v in row:
            incidence[abs(v)] += price
    if not incidence:
        return {}, 0, 0
    best = dict.fromkeys(incidence, 2)
    cost = chart_price(rows, best, prices)
    if not cost:
        return best, 0, 0
    recognized, _ = pair_orientation(rows)
    for chart in (dict.fromkeys(incidence, 0), recognized):
        alternate = chart_price(rows, chart, prices)
        if alternate < cost:
            best, cost = chart, alternate
    lower = local_cost_bound(rows, prices)
    polarities = defaultdict(set)
    for row in rows:
        for l in row:
            polarities[abs(l)].add(l > 0)
    neutral = {v: 1 if len(signs) == 2 else (0 if True in signs else 2)
               for v, signs in polarities.items()}
    score, slope = fractional_price(rows, prices, neutral, 2)
    plane = score-sum(slope[v]*neutral[v] for v in neutral)+2*sum(min(0, a) for a in slope.values())
    lower = max(lower, -((-plane)//4))
    if cost <= 6*lower:
        return best, cost, 0

    n, load = len(incidence), max(incidence.values())
    length_root = 1
    scale = 2*load
    values = {v: w*scale//2 for v, w in best.items()}
    total_slope = dict.fromkeys(values, 0)
    intercept = t = 0
    best_score = None
    while True:
        for _ in range(length_root*length_root):
            t += 1
            score, slope = fractional_price(rows, prices, values, scale)
            if best_score is None or score*best_scale < best_score*scale:
                best_score, best_scale, best_values = score, scale, values.copy()
            # Twice the intercept of each supporting plane is an integer.
            plane = score-sum(slope[v]*values[v] for v in values)
            if plane % scale:
                raise ArithmeticError("a supporting plane has an unexpected constant")
            intercept += plane//scale
            for v, coeff in slope.items():
                total_slope[v] += coeff
            lower_num = intercept+sum(min(0, a) for a in total_slope.values())
            lower = max(lower, -((-lower_num)//(2*t)))
            if cost <= 6*lower:
                return best, cost, t
            if 6*best_score < (6*lower+1)*2*best_scale:
                break
            for v, coeff in slope.items():
                values[v] = min(scale, max(0, values[v]-coeff))
        else:
            if length_root < 12*n*load:
                length_root *= 2
                scale *= 2
                values = {v: 2*x for v, x in values.items()}
                continue
        alternative, chart = rounded_chart(rows, prices, best_values, best_scale)
        return (chart, alternative, t) if alternative < cost else (best, cost, t)


def repair_prices(rows):
    """A deleted corner pays for its entire scope's maximum possible occurrence weight."""
    scopes = grouped(rows)
    degree = defaultdict(int)
    for sites, holes in scopes.items():
        for v in sites:
            degree[v] += len(holes)
    prices = []
    bounds = {}
    for sites, holes in scopes.items():
        bounds[sites] = min(5-degree[v]+len(holes) for v in sites)
    if any(x > 5 for x in degree.values()):
        raise ValueError("the observed distinct corners exceed the old occurrence degree")
    for row in rows:
        ordered = sorted(row, key=abs)
        sites = tuple(map(abs, ordered))
        corner = sum((l < 0) << k for k, l in enumerate(ordered))
        allowed = set(range(8))-scopes[sites]
        prices.append(bounds[sites]*min((corner ^ y).bit_count() for y in allowed))
    return prices


def tolerant_original_word(clauses):
    rows = sorted(set(tuple(sorted(row, key=abs)) for row in clauses))
    graph = defaultdict(set)
    for row in rows:
        for a, b in combinations(map(abs, row), 2):
            graph[a].add(b)
            graph[b].add(a)
    word, diagnostics = {}, []
    for names in components(graph):
        local = [row for row in rows if abs(row[0]) in names]
        prices = repair_prices(local)
        weights, cost, steps = approximate_chart(local, prices)
        retained = [row for row in local if sum(literal_weight(l, weights) for l in row) <= 2]
        chosen = qhorn_word(retained, weights)
        if chosen is None:
            raise ValueError("the retained q-Horn subformula is unsatisfiable")
        word.update(chosen)
        diagnostics.append((len(names), len(local), cost, steps))
    return word, diagnostics


def nearest_scope_choices(original, word, relations):
    chosen = []
    for axes, (_, words) in zip(original.local_axes, relations, strict=True):
        axes = sorted(axes, key=lambda item: abs(item[1]))
        def distance(label):
            changes = tuple(word[abs(v)] ^ (v < 0) ^ label[k] for k, v in axes)
            return sum(changes), changes
        chosen.append(min(words, key=distance))
    return chosen


def native_tolerant_word(printed):
    source = NativeQueryBanks.read(printed)
    relations, union = marked_relations(source.supports)
    original = recover_original(relations, union)
    candidate, charts = tolerant_original_word(original.clauses)
    labels = nearest_scope_choices(original, candidate, relations)
    raw = {}
    for label, (_, witnesses) in zip(labels, relations):
        raw.update(witnesses[label])
    native, lost = source.lift_with_loss(raw)
    return native, lost, charts
