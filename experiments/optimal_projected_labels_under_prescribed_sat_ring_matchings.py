"""Price constrained two-scope labels and construct forced-head signs against a matching menu."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

import networkx as nx

from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import RingEncoding
from independent_separating_parities_for_two_scope_sat import minimize_cycle, read_scopes, residual_cycles


def optimal_labels(counts, matching, *, pinned_bits=None):
    """Minimize the number of disagreeing sites over all corner choices with the high pins."""
    totals, holes, incident = read_scopes(counts)
    pins = {}
    for s, weight in totals.items():
        selected = matching.intersection(s)
        if len(selected) != 1:
            raise ValueError("the supplied sites do not form a perfect matching")
        v, = selected
        if weight == 3:
            choices = [b for b in (0, 1) if sum(h >> s.index(v) & 1 == b for h in holes[s]) <= 1]
            bit = choices[0] if pinned_bits is None else pinned_bits[v]
            if bit not in choices:
                raise ValueError("the supplied high pin leaves more than one forbidden pair")
            pins[v] = bit
    labels = {}
    cost = 0
    for cycle in residual_cycles(incident, pins):
        steps, corners = [], []
        for v, scope, w in cycle:
            fixed, = matching.intersection(scope)
            left, right, pin = (scope.index(e) for e in (v, w, fixed))
            allowed = set(range(8)) - holes[scope]
            if totals[scope] == 3:
                allowed = {h for h in allowed if h >> pin & 1 == pins[fixed]}
            table, args = {}, {}
            for x, y in product(range(2), repeat=2):
                table[x, y], args[x, y] = min(
                    (int((h >> left & 1) != x) + int((h >> pin & 1) != pins[fixed]), h)
                    for h in allowed if h >> right & 1 == y
                )
            steps.append((v, w, table))
            corners.append(args)
        price, word = minimize_cycle(steps)
        cost += price
        for (v, scope, w), args in zip(cycle, corners, strict=True):
            labels[scope] = args[word[v], word[w]]
    disagree = 0
    for v, ends in incident.items():
        agree = {labels[s] >> s.index(v) & 1 for s in ends}
        disagree += len(agree) == 2
    if disagree != cost:
        raise ArithmeticError("the optimizing label trace has a different number of disagreements")
    return cost, labels


def schedule_from_values(system, variable_values, seed):
    """A perfect matching using only the order of occurrences and a prescribed old word."""
    rng = Random(seed)
    m = len(system.old)
    active = set()
    route = {}
    options = defaultdict(list)
    for v, ring in system.rings.items():
        b = variable_values[v]
        for before, i in zip(ring[-1:] + ring[:-1], ring):
            x, y, _, _ = system.sites(i)
            active.add(y if b else x)
            route[i] = i if b else before
            options[i//3, m+route[i]//3].append(i)
    graph = nx.Graph()
    edges = list(options)
    rng.shuffle(edges)
    graph.add_edges_from(edges)
    matched = nx.algorithms.bipartite.maximum_matching(graph, top_nodes=range(m))
    for clause in range(m):
        i = rng.choice(options[clause, matched[clause]])
        literal = system.old[clause][i % 3]
        x, y, z, _ = system.sites(i)
        active.remove(y if variable_values[abs(literal)] else x)
        active.update((z, system.sites(route[i])[3]))
    return active


def demands(system, schedule):
    chosen = {}
    for j, row in enumerate(system.old):
        for k, lit in enumerate(row):
            x, y, _, _ = RingEncoding.sites(3*j+k)
            if x in schedule or y in schedule:
                chosen.setdefault(abs(lit), int(y in schedule))
    return chosen


def signs_against_menu(groups, exterior, menu):
    """Use exact conditional expectations, then give each exterior a value-one break."""
    n = 3*len(groups)
    if n % 12:
        raise ValueError("this integral calibration uses a number of old sites divisible by twelve")
    group_of = {v: i for i, s in enumerate(groups) for v in s}
    touches = defaultdict(list)
    for j, scope in enumerate(exterior):
        for i in {group_of[v] for v in scope}:
            touches[i].append(j)
    base = Fraction(2, 3)
    schedules = [tuple(sum(v in votes for v in s) for s in groups) for votes in menu]
    factors = [[1-Fraction(k, 18) for k in ks] for ks in schedules]
    weights = [base**(-n//12)*prod(fs) for fs in factors]
    chosen = {}

    def bad_probability(scope):
        if len({group_of[v] for v in scope}) < 3:
            return Fraction(0)
        p = Fraction(1)
        for v in scope:
            i = group_of[v]
            if i not in chosen:
                p /= 6
            elif chosen[i] != (v, 0):
                return Fraction(0)
        return p

    penalty = Fraction(48, n)
    initial = sum(weights) + penalty*sum(bad_probability(s) for s in exterior)
    for i, scope in enumerate(groups):
        remaining = [w/fs[i] for w, fs in zip(weights, factors, strict=True)]
        candidates = []
        for v, b in product(scope, range(2)):
            chosen[i] = v, b
            updates = [w*base if v in votes and votes[v] != b else w
                       for w, votes in zip(remaining, menu, strict=True)]
            value = sum(updates) + penalty*sum(bad_probability(exterior[j]) for j in touches[i])
            candidates.append((value, v, b, updates))
        _, site, value, weights = min(candidates)
        chosen[i] = site, value
    heads = dict(chosen.values())
    before = [sum(v in votes and votes[v] != b for v, b in heads.items()) for votes in menu]
    changed = []
    for s in exterior:
        if all(heads.get(v, 1) == 0 for v in s):
            heads[s[0]] = 1
            changed.append(s[0])
    after = [sum(v in votes and votes[v] != b for v, b in heads.items()) for votes in menu]
    if sum(base**(c-n//12) for c in before) + penalty*len(changed) > initial:
        raise ArithmeticError("the conditional expectation increased")
    return heads, initial, before, after, changed
