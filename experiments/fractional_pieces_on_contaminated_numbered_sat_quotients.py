"""Fit small site sets to signed quartet weights and charge the rounded partition exactly."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction

from connected_piece_fits_on_branching_numbered_sat_quotients import connected_sets, neighbors_and_rows
from measured_cuts_on_the_numbered_folded_sat_quotient import (
    CutPartition, cut_partition, fit_partition, orient_cut_pieces,
)
from ordered_connected_words_from_weighted_signed_cuts import verified_ordered_cut_pair


def piece_menu(counts, limit):
    """Include all asymptotically affordable connected sets and two measured ball partitions."""
    adjacent, incident = neighbors_and_rows(counts)
    weights = {s: sum(w.values()) for s,w in counts.items()}
    total = sum(weights.values())
    degree = max(2, max(map(len, adjacent.values())))
    size, walks = 1, 1
    while size < limit and walks*degree**2 <= total:
        size += 1
        walks *= degree**2
    menu = {frozenset(s) for s in weights}
    if size >= 4:
        menu.update(s for s in connected_sets(adjacent, size) if len(s) >= 4)
    levels = Counter()
    for weight in weights.values():
        levels[weight] += weight
    threshold = spent = 0
    for value, mass in sorted(levels.items()):
        if 16*(spent + mass) > total:
            break
        threshold = value
        spent += mass
    partitions = [cut_partition(counts, limit, threshold=t) for t in sorted({0, threshold})]
    for plan in partitions:
        menu.update(plan.pieces)
    values = {}
    for part in menu:
        touched = set().union(*(incident[v] for v in part))
        inside = [s for s in touched if all(v in part for v in s)]
        if inside:
            # A site covered by no internal scope can be assigned elsewhere at the same value.
            useful = frozenset(v for s in inside for v in s)
            values[useful] = sum(weights[s] for s in inside)
    starts = [tuple(frozenset(v for s in table for v in s) for table in plan.tables if table)
              for plan in partitions]
    return values, starts


@dataclass
class Packing:
    weights: dict
    preserved: Fraction
    upper: Fraction
    dual: dict


def fractional_packing(row_weights, values, starts=(), *, tolerance=Fraction(1, 1024), use_solver=True, arity=4):
    """Produce a rational feasible packing within tolerance times total mass of optimum."""
    if not 0 < tolerance < 1:
        raise ValueError("expected a tolerance strictly between zero and one")
    if type(arity) is not int or arity < 1:
        raise ValueError("expected a positive uniform row arity")
    if not row_weights or any(len(set(s)) != arity or len(s) != arity or w <= 0 for s, w in row_weights.items()):
        raise ValueError("expected positive weights on distinct sites of the given arity")
    if any(not part or weight <= 0 for part, weight in values.items()):
        raise ValueError("expected nonempty pieces of positive internal weight")
    if not values:
        return Packing({}, Fraction(), Fraction(), {})
    total = sum(row_weights.values())
    menu = sorted(values, key=lambda s: (len(s), tuple(sorted(s))))
    vertices = sorted({v for s in menu for v in s})
    incident = {v: [] for v in vertices}
    for j,s in enumerate(menu):
        for v in s:
            incident[v].append(j)
    packed = []
    used = set()
    for s in sorted(menu, key=lambda s: (-Fraction(values[s], len(s)), -values[s], tuple(sorted(s)))):
        if not used.intersection(s):
            packed.append(s)
            used.update(s)
    candidates = [packed]
    for parts in starts:
        parts = tuple(parts)
        if any(s not in values for s in parts) or sum(map(len, parts)) != len(set().union(*parts)):
            raise ValueError("expected disjoint warm-start pieces in the menu")
        candidates.append(parts)
    initial = max(candidates, key=lambda parts: sum(values[s] for s in parts))
    best = {s: Fraction(1) for s in initial}
    value = sum((values[s] for s in initial), Fraction())
    # Charging each piece to one site gives a feasible dual. Equality certifies
    # the incumbent itself, which every later update replaces only on strict gain.
    for representative in (min, max):
        prices = Counter()
        for part in menu:
            v = representative(part)
            prices[v] = max(prices[v], values[part])
        if sum(prices.values()) == value:
            return Packing(best, value, value, {v: Fraction(prices[v]) for v in vertices})
    # Splitting each row equally among its vertices gives a feasible dual.
    dual = Counter()
    for scope, w in row_weights.items():
        for v in scope:
            dual[v] += Fraction(w, arity)
    sums = [sum(dual[v] for v in s) for s in menu]
    if any(price < values[s] for s, price in zip(menu, sums)):
        raise ValueError("piece weight exceeds the available incident row mass")
    for v in vertices:
        drop = min([dual[v], *(sums[j]-values[menu[j]] for j in incident[v])])
        dual[v] -= drop
        for j in incident[v]:
            sums[j] -= drop
    upper = sum(dual.values())
    best_dual = dict(dual)
    if upper - value <= tolerance*total:
        return Packing(best, value, upper, best_dual)

    if use_solver:
        try:
            import z3
        except ImportError:
            pass
        else:
            solver = z3.Optimize()
            solver.set(rlimit=750000)
            variables = [z3.Real(f"piece_{j}") for j in range(len(menu))]
            solver.add(*(x >= 0 for x in variables))
            solver.add(*(z3.Sum([variables[j] for j in incident[v]]) <= 1 for v in vertices))
            target = solver.maximize(z3.Sum([values[s]*x for s,x in zip(menu, variables)]))
            status = solver.check()
            ceiling = target.upper() if status == z3.sat else None
            if ceiling is not None and (z3.is_int_value(ceiling) or z3.is_rational_value(ceiling)):
                bound = Fraction(ceiling.as_long()) if z3.is_int_value(ceiling) else ceiling.as_fraction()
                model = solver.model()
                point = {}
                for s,x in zip(menu, variables):
                    p = model.eval(x, model_completion=True)
                    amount = Fraction(p.numerator_as_long(), p.denominator_as_long())
                    if amount:
                        point[s] = amount
                objective = sum(values[s]*w for s,w in point.items())
                if (min(point.values(), default=0) >= 0 and
                        all(sum(point.get(menu[j], 0) for j in incident[v]) <= 1 for v in vertices)):
                    if objective > value:
                        value, best = objective, point
                    if bound < upper:
                        # Accept a better upper bound only with explicit feasible rational prices.
                        witness = z3.Solver()
                        witness.set(rlimit=750000)
                        y = {v: z3.Real(f"vertex_{v}") for v in vertices}
                        witness.add(*(p >= 0 for p in y.values()))
                        witness.add(*(z3.Sum([y[v] for v in s]) >= values[s] for s in menu))
                        witness.add(z3.Sum(list(y.values())) <= z3.Q(bound.numerator, bound.denominator))
                        if witness.check() == z3.sat:
                            model = witness.model()
                            candidate = {v: model.eval(p, model_completion=True).as_fraction() for v,p in y.items()}
                            if (min(candidate.values()) >= 0 and
                                    all(sum(candidate[v] for v in s) >= values[s] for s in menu)):
                                upper, best_dual = sum(candidate.values()), candidate
                    if 0 <= upper-value <= tolerance*total:
                        return Packing(best, value, upper, best_dual)

    # Exact positive packing with multiplicative vertex prices and unit augmentations.
    # The maximal load, used as denominator, reaches the cap in at most n*cap steps.
    eps = Fraction(tolerance)
    cap = (2*len(vertices).bit_length()*eps.denominator**2 + eps.numerator**2-1)//eps.numerator**2
    prices = dict.fromkeys(vertices, Fraction(1))
    loads, multiplicities = Counter(), Counter()
    achieved = largest = 0
    while largest < cap:
        ratios = [sum(prices[v] for v in s)/values[s] for s in menu]
        j = min(range(len(menu)), key=ratios.__getitem__)
        price_bound = sum(prices.values())/ratios[j]
        if price_bound < upper:
            upper = price_bound
            best_dual = {v: p/ratios[j] for v,p in prices.items()}
        s = menu[j]
        multiplicities[s] += 1
        achieved += values[s]
        for v in s:
            loads[v] += 1
            prices[v] *= 1+eps
            largest = max(largest, loads[v])
        scaled = Fraction(achieved, largest)
        if scaled > value:
            value = scaled
            best = {part: Fraction(n, largest) for part,n in multiplicities.items()}
        if upper-value <= eps*total:
            return Packing(best, value, upper, best_dual)
    raise ArithmeticError("multiplicative packing exceeded its proved dual-gap budget")


def first_hit_partition(row_weights, packing):
    """Derandomize first-hit rounding with the exact printed weights and conditional costs."""
    rates = {part: Fraction(weight) for part, weight in packing.weights.items()}
    names = {v for s in row_weights for v in s}
    covers = Counter()
    for part, rate in rates.items():
        for v in part:
            covers[v] += rate
    if any(v not in names or rate > 1 for v, rate in covers.items()) or any(w <= 0 for w in rates.values()):
        raise ValueError("expected a feasible nonnegative site packing")
    for v in names:
        if covers[v] < 1:
            key = frozenset((v,))
            rates[key] = rates.get(key, Fraction()) + 1-covers[v]
    groups = sorted(rates, key=lambda s: (len(s), tuple(sorted(s))))
    by_site = defaultdict(set)
    for j, part in enumerate(groups):
        for v in part:
            by_site[v].add(j)
    deltas = [Fraction() for _ in groups]
    touches = [[] for _ in groups]
    coefficients = {}
    expected = Fraction()
    for scope, w in row_weights.items():
        hit = set.union(*(by_site[v] for v in scope))
        inside = set.intersection(*(by_site[v] for v in scope))
        partial = 1-sum(rates[groups[j]] for j in inside)/sum(rates[groups[j]] for j in hit)
        expected += w*partial
        coefficients[scope] = [(j, w*(int(j not in inside)-partial)) for j in hit]
        for j,delta in coefficients[scope]:
            deltas[j] += delta
            touches[j].append(scope)
    remaining = set(names)
    pieces = []
    while remaining:
        j = min((j for j, part in enumerate(groups) if not remaining.isdisjoint(part)),
                key=lambda j: (deltas[j], -len(groups[j]), j))
        if deltas[j] > 0:
            raise ArithmeticError("no improving positive-rate first hit")
        part = frozenset(remaining.intersection(groups[j]))
        pieces.append(part)
        remaining.difference_update(part)
        for scope in touches[j]:
            for i, delta in coefficients.pop(scope, ()):
                deltas[i] -= delta
    return tuple(pieces), expected


def fit_fractional_quartets(counts, limit, *, tolerance=Fraction(1, 1024), extra_pieces=()):
    """Return a named signed fit, its fractional objective certificate and first-hit bound."""
    if type(limit) is not int or limit < 4 or not counts:
        raise ValueError("expected a nonempty table and room for one quartet")
    row_weights = {s: sum(w.values()) for s,w in counts.items()}
    values, starts = piece_menu(counts, limit)
    sites = {v for scope in counts for v in scope}
    for proposed in extra_pieces:
        part = frozenset(proposed)
        if not 1 <= len(part) <= limit or not part <= sites:
            raise ValueError("extra piece must lie on the received sites and fit the cap")
        inside = [s for s in counts if part.issuperset(s)]
        if inside:
            useful = frozenset(v for s in inside for v in s)
            values[useful] = sum(row_weights[s] for s in inside)
    packing = fractional_packing(row_weights, values, starts, tolerance=tolerance)
    pieces, expected = first_hit_partition(row_weights, packing)
    owner = {v: j for j, part in enumerate(pieces) for v in part}
    tables = [dict() for _ in pieces]
    cut = 0
    for scope, weights in counts.items():
        j = owner[scope[0]]
        if all(owner[v] == j for v in scope):
            tables[j][scope] = weights
        else:
            cut += row_weights[scope]
    if cut > expected:
        raise ArithmeticError("rounded deletion exceeds its first-hit price")
    fit = fit_partition(counts, CutPartition(pieces, tables, cut, 0))
    return orient_cut_pieces(counts, fit), packing, expected


def fractional_numbered_pair(printed, *, state_power=3):
    """Compare the cyclic and full-bank LP fits on the actual ordered private clauses."""
    def fit_counts(counts, limit):
        return fit_fractional_quartets(counts, max(4, limit))[0]
    return verified_ordered_cut_pair(printed, state_power=state_power, fit_counts=fit_counts)
