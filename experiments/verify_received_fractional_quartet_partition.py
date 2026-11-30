"""Exact verification of a reported quartet packing, dual prices and ordered cut pieces."""

from collections import Counter
from fractions import Fraction


def require(value, message):
    if not value:
        raise ValueError(message)


def verified_rates(counts, menu, packing, limit, tolerance):
    """Price every offered piece directly from the input, then complete every site capacity."""
    masses = {scope: sum(weights.values()) for scope, weights in counts.items()}
    sites = set().union(*masses)
    rational = (int, Fraction)
    require(all(len(scope) == len(set(scope)) == 4 and
                all(t in (0, 1) and type(w) is int and w >= 0 for t, w in counts[scope].items()) and
                mass > 0 for scope, mass in masses.items()), "invalid signed quartet")
    require(set(packing.weights).issubset(menu), "unknown primal piece")
    require(all(type(w) in rational and w > 0 for w in packing.weights.values()), "invalid primal rate")
    require(packing.dual is not None and packing.dual.keys() <= sites, "unknown dual site")
    require(all(type(w) in rational and w >= 0 for w in packing.dual.values()), "invalid dual price")
    require(all(type(w) in rational for w in (packing.upper, packing.preserved)), "inexact bound")
    primal = Fraction()
    for part, claimed in menu.items():
        require(part and len(part) <= limit and part <= sites, "invalid candidate piece")
        actual = sum(w for scope, w in masses.items() if part.issuperset(scope))
        require(actual == claimed, "incorrect menu profit")
        primal += actual * packing.weights.get(part, 0)
        price = sum(packing.dual.get(v, 0) for v in part)
        require(price >= actual, "dual constraint below piece profit")
    dual = sum(packing.dual.values())
    require(primal == packing.preserved and dual == packing.upper, "objective mismatch")
    require(0 <= dual - primal <= tolerance * sum(masses.values()), "uncertified gap")

    rates = dict(packing.weights)
    for site in sites:
        load = sum(rate for part, rate in packing.weights.items() if site in part)
        require(load <= 1, "site capacity exceeded")
        if load < 1:
            single = frozenset((site,))
            rates[single] = rates.get(single, 0) + 1 - load
    require(all(sum(rate for part, rate in rates.items() if site in part) == 1
                for site in sites), "singleton completion failed")
    return masses, rates


def verify_first_hits(masses, rates, pieces, claimed_expected):
    """Recompute the conditional cost for every possible next group on untouched scopes."""
    remaining = set().union(*masses)
    regions = {scope: frozenset(scope) for scope in masses}
    pending = {}
    for scope, names in regions.items():
        contained = sum(w for part, w in rates.items() if names <= part)
        touched = sum(w for part, w in rates.items() if names & part)
        pending[scope] = masses[scope] * (1 - Fraction(contained, touched))
    potential = sum(pending.values())
    require(type(claimed_expected) in (int, Fraction) and potential == claimed_expected,
            "incorrect first-hit mean")
    trace = [potential]
    charged = 0
    for chosen in pieces:
        choices = {part: remaining & part for part in rates if remaining & part}
        require(chosen and chosen in choices.values(), "piece cannot be a first hit")
        changes = {}
        for part, step in choices.items():
            changes[part] = sum(
                (0 if names <= step else masses[scope]) - pending[scope]
                for scope in pending if (names := regions[scope]) & step)
        require(sum(rates[part] * delta for part, delta in changes.items()) == 0,
                "conditional average does not preserve the potential")
        change = min(changes[p] for p, step in choices.items() if step == chosen)
        require(change == min(changes.values()) and change <= 0, "rounding did not minimize the next cost")
        for scope in tuple(pending):
            if regions[scope] & chosen:
                if not regions[scope] <= chosen:
                    charged += masses[scope]
                del pending[scope]
        potential = charged + sum(pending.values())
        require(potential == trace[-1] + change, "conditional cost disagrees with resolved scopes")
        trace.append(potential)
        remaining.difference_update(chosen)
    require(not remaining and not pending, "incomplete rounded partition")
    return tuple(trace)


def verify_fit(counts, menu, packing, limit, fit, expected, tolerance=Fraction(1, 1024)):
    masses, rates = verified_rates(counts, menu, packing, limit, tolerance)
    trace = verify_first_hits(masses, rates, fit.pieces, expected)
    owner = {v: i for i, part in enumerate(fit.pieces) for v in part}
    require(set(fit.word) == owner.keys() and all(b in (0, 1) for b in fit.word.values()),
            "incomplete binary type word")
    discarded = Counter()
    internal = measured = 0
    for scope, weights in counts.items():
        error = weights.get(1 ^ (sum(fit.word[v] for v in scope) % 2), 0)
        measured += error
        if len({owner[v] for v in scope}) == 1:
            internal += error
        else:
            discarded.update(weights)
    require(trace[-1] == discarded.total() == fit.cut_weight and fit.excluded_weight == 0,
            "cut omitted a signed multiplicity")
    require((internal, measured) == (fit.internal_loss, fit.measured_loss), "incorrect signed word cost")
    return trace, discarded
