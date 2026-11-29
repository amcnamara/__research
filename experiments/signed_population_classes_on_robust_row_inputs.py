"""Minimize a signed ternary loss over interchangeable old sites and enclose its native row mean."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise, product
from math import ceil, comb, prod

from positive_wire_contraction_for_the_robust_row_mean import recover_source, row_estimate
from preparing_biased_sections_through_random_cluster_bonds import coefficients


@dataclass
class Classes:
    members: tuple
    index: dict
    gauge: dict
    parity: frozenset
    error: Fraction


def quantize(value, unit):
    """Nearest multiple with an odd rounding rule under sign changes."""
    magnitude = ((2*abs(value) + unit) // (2*unit)) * unit
    return magnitude if value >= 0 else -magnitude


def exchange_signs(incident, a, b):
    """Signs of swaps preserving the coefficient table, with both-site terms fixed."""
    left = {other: w for other, w in incident[a].items() if b not in other}
    right = {other: w for other, w in incident[b].items() if a not in other}
    if left.keys() != right.keys():
        return ()
    return tuple(flip for flip in (0, 1)
                 if all(w == (-1 if flip else 1)*right[other] for other, w in left.items()))


def projection_error(coeff, groups, index, gauge, parity):
    """Fourier l1 distance of the original loss to its signed group average."""
    weights = defaultdict(list)
    for term, value in coeff.items():
        signature = tuple(sorted(index[v] for v in term))
        weights[signature].append(value * (-1)**sum(gauge[v] for v in term))
    radius = Fraction(0)
    for signature, values in weights.items():
        degrees = Counter(signature)
        if any(c in parity and r < len(groups[c]) for c, r in degrees.items()):
            radius += sum(map(abs, values))
        else:
            multiplicity = prod(comb(len(groups[c]), r) for c, r in degrees.items())
            mean = Fraction(sum(values), multiplicity)
            radius += sum(abs(v-mean) for v in values) + (multiplicity-len(values))*abs(mean)
    return radius/8


def recognize(clauses, unit=1):
    if type(unit) is not int or unit < 1:
        raise ValueError("the coefficient unit must be a positive integer")
    if not clauses or any(len(c) != 3 or len({abs(v) for v in c}) != 3
                          or any(type(v) is not int or not v for v in c) for c in clauses):
        raise ValueError("expected a nonempty proper signed ternary formula")
    names = sorted({abs(v) for c in clauses for v in c})
    coeff = coefficients(clauses)
    incident = {v: {} for v in names}
    for term, value in coeff.items():
        rounded = quantize(value, unit)
        if rounded:
            for v in term:
                incident[v][tuple(i for i in term if i != v)] = rounded
    groups, gauge, parity = [], {}, set()
    for v in names:
        for c, members in enumerate(groups):
            signs = exchange_signs(incident, members[0], v)
            if signs:
                members.append(v)
                gauge[v] = signs[0]
                if len(signs) == 2:
                    parity.add(c)
                break
        else:
            gauge[v] = 0
            groups.append([v])
    index = {v: c for c, members in enumerate(groups) for v in members}
    groups = tuple(tuple(group) for group in groups)
    error = projection_error(coeff, groups, index, gauge, parity)
    return Classes(groups, index, gauge, frozenset(parity), error)


def clause_types(clauses, classes):
    """Each class records its required number of distinct zero and one sites."""
    counts = Counter()
    for row in clauses:
        bits = defaultdict(list)
        for lit in row:
            v = abs(lit)
            bits[classes.index[v]].append(int(lit < 0) ^ classes.gauge[v])
        kind = tuple(sorted((c, len(req)-sum(req), sum(req)) for c, req in bits.items()))
        counts[kind] += 1
    return counts


def pinned_probability(size, state, zeros, ones, parity):
    """A specified pattern under a uniform fixed-population or fixed-parity word."""
    degree = zeros+ones
    if parity:
        if degree < size:
            return Fraction(1, 1 << degree)
        return Fraction(int(state == ones % 2), 1 << max(0, degree-1))
    return Fraction(comb(state, ones) * comb(size-state, zeros), comb(size, degree)*comb(degree, ones))


def domains_and_error(classes, types, mesh, perfect=False):
    if type(mesh) is not int or mesh < 1:
        raise ValueError("the population mesh must be a positive integer")
    domains, gaps = {}, {}
    for c, members in enumerate(classes.members):
        size = len(members)
        if c in classes.parity:
            domain = (0,) if size > 3 else (0, 1)
        elif perfect and size >= 5:
            domain = (0, size)
        elif size <= mesh or perfect:
            domain = tuple(range(size+1))
        else:
            domain = tuple(j*size//mesh for j in range(mesh+1))
        domains[c] = domain
        gaps[c] = max((b-a for a, b in pairwise(domain)), default=0)
    error = Fraction(0)
    for kind, count in types.items():
        for c, zeros, ones in kind:
            degree = zeros+ones
            if degree >= 2 and c not in classes.parity:
                size = len(classes.members[c])
                error += Fraction(count*comb(degree, 2)*(gaps[c]**2//4), size*(size-1))
    return domains, error


def population_coefficients(clauses, classes):
    """Project the original signed Fourier table, including cancellations between printed scopes."""
    totals = Counter()
    for term, coefficient in coefficients(clauses).items():
        kind = tuple(sorted(classes.index[v] for v in term))
        if any(c in classes.parity and kind.count(c) < len(classes.members[c]) for c in kind):
            continue
        totals[kind] += coefficient * (-1)**sum(classes.gauge[v] for v in term)
    return {kind: weight for kind, weight in totals.items() if weight}


def character_mean(size, population, degree, parity):
    if parity:
        return (-1)**population if size == degree else 0
    value = sum((-1)**ones * comb(population, ones) * comb(size-population, degree-ones)
                for ones in range(degree+1))
    return Fraction(value, comb(size, degree))


def population_minimum(clauses, classes, domains, order=None):
    """Contract surviving signed Fourier interactions and record a minimizing grid state."""
    grouped = defaultdict(list)
    for kind, weight in population_coefficients(clauses, classes).items():
        powers = tuple(sorted(Counter(kind).items()))
        grouped[tuple(c for c, _ in powers)].append((powers, weight))
    factors = [((), {(): Fraction(len(clauses), 8)})]
    trace, peak = [], 1
    for scope, entries in grouped.items():
        table = {}
        for values in product(*(domains[c] for c in scope)):
            score = sum(weight * prod(character_mean(len(classes.members[c]), h, r, c in classes.parity)
                                      for (c, r), h in zip(powers, values))
                        for powers, weight in entries)
            table[values] = Fraction(score, 8)
        factors.append((scope, table))
        peak = max(peak, len(table))
    remaining = set(domains)
    if order is not None:
        order = tuple(order)
        if len(order) != len(remaining) or set(order) != remaining:
            raise ValueError("the elimination order must contain each population once")
    while remaining:
        def neighborhood(c):
            return {v for scope, _ in factors if c in scope for v in scope} | {c}
        if order is None:
            c = min(remaining, key=lambda i: (prod(len(domains[j]) for j in neighborhood(i)), i))
        else:
            c = order[len(trace)]
        scope = tuple(sorted(neighborhood(c)-{c}))
        local = [(part, table) for part, table in factors if c in part]
        factors = [(part, table) for part, table in factors if c not in part]
        peak = max(peak, len(domains[c])*prod(len(domains[i]) for i in scope))
        table, chosen = {}, {}
        for context in product(*(domains[i] for i in scope)):
            assignment = dict(zip(scope, context))
            def value(h):
                assignment[c] = h
                return sum(t[tuple(assignment[i] for i in part)] for part, t in local)
            table[context], chosen[context] = min((value(h), h) for h in domains[c])
        factors.append((scope, table))
        trace.append((c, scope, chosen))
        remaining.remove(c)
    state = {}
    for c, scope, chosen in reversed(trace):
        state[c] = chosen[tuple(state[i] for i in scope)]
    return sum(t[()] for _, t in factors), state, peak


def loss(clauses, word):
    return sum(all(word[abs(v)] == int(v < 0) for v in row) for row in clauses)


def named_word(clauses, classes, state):
    if not classes.error:
        return {v: int(j < state[c]) ^ classes.gauge[v]
                for c, group in enumerate(classes.members) for j, v in enumerate(group)}
    sizes = {c: len(g) for c, g in enumerate(classes.members)}
    left, fixed = state.copy(), {}
    def mean():
        score = Fraction(0)
        for row in clauses:
            needed = defaultdict(list)
            for lit in row:
                v = abs(lit)
                target = int(lit < 0) ^ classes.gauge[v]
                if v in fixed:
                    if fixed[v] != target:
                        break
                else:
                    needed[classes.index[v]].append(target)
            else:
                score += prod(pinned_probability(sizes[c], left[c], len(bits)-sum(bits), sum(bits),
                                                 c in classes.parity) for c, bits in needed.items())
        return score
    for c, group in enumerate(classes.members):
        for v in group:
            sizes[c] -= 1
            original = left[c]
            options = []
            for bit in (0, 1):
                rest = (original ^ bit) if c in classes.parity else original-bit
                if (c in classes.parity and (sizes[c] or rest == 0)) or (c not in classes.parity and 0 <= rest <= sizes[c]):
                    fixed[v], left[c] = bit, rest
                    options.append((mean(), bit, rest))
            _, fixed[v], left[c] = min(options)
    return {v: bit ^ classes.gauge[v] for v, bit in fixed.items()}


@dataclass
class Optimum:
    lower: int
    upper: int
    word: dict
    classes: Classes
    states: dict
    peak: int
    grid_error: Fraction
    average_loss: Fraction


def solve(clauses, *, mesh=1024, unit=1, perfect=False, order=None):
    clauses = tuple(clauses)
    classes = recognize(clauses, unit)
    types = clause_types(clauses, classes)
    domains, grid_error = domains_and_error(classes, types, mesh, perfect)
    mean, state, peak = population_minimum(clauses, classes, domains, order)
    word = named_word(clauses, classes, state)
    upper = loss(clauses, word)
    lower = max(0, ceil(mean-classes.error-grid_error))
    if perfect:
        lower = max(lower, ceil(mean/10-classes.error))
    if not lower <= upper <= mean:
        raise ArithmeticError("the computed word falls outside the group-average certificate")
    return Optimum(lower, upper, word, classes, state, peak, grid_error, mean)


def estimate_numbered(parities, **options):
    """The reported radius encloses the actual unpinned mean on either registered native print."""
    clauses, gates, rows = recover_source(parities)
    result = solve(clauses, **options)
    lo = Fraction(4*gates+2*result.lower, rows)
    center, radius = row_estimate(len(clauses), gates, rows, result.upper)
    hi = center+radius
    return (lo+hi)/2, (hi-lo)/2, clauses, result
