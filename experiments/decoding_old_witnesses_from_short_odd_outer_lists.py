"""Decode a Boolean SAT word from compatible bounded lists on disjoint copies.

A query is a tuple of zero-based indices in the supplied list of signed clauses.
A response is an odd set of packed local assignments. Positions 3*j through
3*j+2 give the raw bits of copy j in the input clause's displayed literal order.
"""

from collections import defaultdict
from itertools import combinations, islice

from odd_right_labels_for_conditioned_folded_sat_queries import project


class ListPromiseError(ValueError):
    """The data returned by the queried lists failed a necessary condition."""


def parity_set(values):
    result = set()
    for value in values:
        if value in result:
            result.remove(value)
        else:
            result.add(value)
    return result


def restrict_bits(value, positions, width=1):
    mask = (1 << width) - 1
    return sum(((value >> (width * j)) & mask) << (width * i)
               for i, j in enumerate(positions))


def clauses_by_component(clauses):
    incident = defaultdict(list)
    for i, row in enumerate(clauses):
        if len(row) != 3 or 0 in row or len({abs(lit) for lit in row}) != 3:
            raise ValueError("expected proper ternary clauses")
        for lit in row:
            incident[abs(lit)].append(i)
    unseen = set(range(len(clauses)))
    for i in range(len(clauses)):
        if i not in unseen:
            continue
        unseen.remove(i)
        stack = [i]
        component = []
        sites = set()
        while stack:
            row_id = stack.pop()
            component.append(row_id)
            for lit in clauses[row_id]:
                site = abs(lit)
                if site in sites:
                    continue
                sites.add(site)
                for neighbor in incident[site]:
                    if neighbor in unseen:
                        unseen.remove(neighbor)
                        stack.append(neighbor)
        yield tuple(sorted(component))


def failing_clause(clauses, rows, word):
    return next((i for i in rows if not any(word[abs(lit)] == (lit > 0)
                                            for lit in clauses[i])), None)


def insert_independent(basis, value):
    residual = value
    while residual:
        pivot = residual.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = residual
            return True
        residual ^= basis[pivot]
    return False


def differing_projection(labels, local_defaults):
    """Find actual coordinates with an odd off-default bin in polynomial time."""
    all_labels = (1 << len(labels)) - 1
    states = [[(all_labels, ())], []]
    for j, default in enumerate(local_defaults):
        next_states = [[], []]
        bases = [{}, {}]
        for coordinate in range(3):
            ones = sum(((label >> (3*j + coordinate)) & 1) << k
                       for k, label in enumerate(labels))
            expected = (default >> coordinate) & 1
            for bit, mask in enumerate((all_labels ^ ones, ones)):
                for prior_flag, prior in enumerate(states):
                    flag = int(prior_flag or bit != expected)
                    for prior_mask, path in prior:
                        current = prior_mask & mask
                        if insert_independent(bases[flag], current):
                            next_states[flag].append((current, path + (coordinate,)))
        states = next_states
    return next((path for mask, path in states[1] if mask.bit_count() % 2), None)


def minimal_nonsingleton(patterns, dimension):
    positions = tuple(range(dimension))
    for j in range(dimension):
        trial = tuple(i for i in positions if i != j)
        if len(parity_set(restrict_bits(value, trial) for value in patterns)) > 1:
            positions = trial
    minimal = parity_set(restrict_bits(value, positions) for value in patterns)
    if len(positions) < 2 or len(minimal) != (1 << len(positions)) - 1:
        raise ListPromiseError("a minimal nonsingleton binary marginal has the wrong support")
    return positions, minimal


def read_conditioned(clauses, query, copies, cap, live, pins, rows):
    full = [None] * copies
    for j, row in zip(live, rows):
        full[j] = row
    for j, (row, _, _) in pins.items():
        full[j] = row
    labels = tuple(islice(query(tuple(full)), cap + 1))
    if not 0 < len(labels) <= cap or len(labels) % 2 != 1 or len(set(labels)) != len(labels):
        raise ListPromiseError("the original right list must be an odd set within the cap")
    selected = []
    for label in labels:
        if type(label) is not int or label < 0 or label.bit_length() > 3 * copies:
            raise ListPromiseError("a right label is not a packed Boolean tuple")
        for j, row in enumerate(full):
            value = (label >> (3*j)) & 7
            if not any((value >> i) & 1 == (lit > 0)
                       for i, lit in enumerate(clauses[row])):
                raise ListPromiseError("a right label fails its signed clause")
        if all((label >> (3*j + coordinate)) & 1 == bit
               for j, (_, coordinate, bit) in pins.items()):
            selected.append(restrict_bits(label, live, 3))
    return tuple(sorted(parity_set(selected)))


def decode_component(clauses, component, copies, cap, query, trace):
    live = tuple(range(copies))
    pins = {}
    remaining_cap = cap
    while live:
        def read(rows):
            labels = read_conditioned(clauses, query, copies, cap, live, pins, rows)
            if not 0 < len(labels) <= remaining_cap or len(labels) % 2 != 1:
                raise ListPromiseError("the restricted list violates its inherited cap or parity")
            return labels

        words = [{} for _ in live]
        for row in component:
            labels = read((row,) * len(live))
            xor = 0
            for label in labels:
                xor ^= label
            for j, word in enumerate(words):
                for i, literal in enumerate(clauses[row]):
                    bit = (xor >> (3*j + i)) & 1
                    if word.setdefault(abs(literal), bit) != bit:
                        raise ListPromiseError("one named bit has inconsistent parity marginals")
        failures = tuple(failing_clause(clauses, component, word) for word in words)
        if None in failures:
            return words[failures.index(None)]

        labels = read(failures)
        defaults = tuple(sum(word[abs(lit)] << i for i, lit in enumerate(clauses[row]))
                         for row, word in zip(failures, words))
        coordinates = differing_projection(labels, defaults)
        if coordinates is None:
            raise ListPromiseError("singleton projections on failed clauses require a larger list")
        patterns = parity_set(project(label, coordinates) for label in labels)
        positions, marginal = minimal_nonsingleton(patterns, len(live))
        branch = min(marginal)
        for i, j in enumerate(positions):
            pins[live[j]] = (failures[j], coordinates[j], (branch >> i) & 1)
        remaining_cap -= len(marginal) - 1
        if trace is not None:
            trace.append((len(live), len(positions), len(marginal), remaining_cap))
        frozen = set(positions)
        live = tuple(copy for j, copy in enumerate(live) if j not in frozen)
    raise ListPromiseError("the frozen queries exhausted the available copies")


def decode_old_word(clauses, copies, cap, query, trace=None):
    """Use at most (m + component count)*(cap+1)/2 queries on every valid input."""
    if type(copies) is not int or type(cap) is not int or not 1 <= cap <= copies or cap % 2 != 1:
        raise ValueError("expected a positive odd support cap at most the copy count")
    clauses = tuple(tuple(row) for row in clauses)
    result = {}
    for component in clauses_by_component(clauses):
        result.update(decode_component(clauses, component, copies, cap, query, trace))
    if failing_clause(clauses, range(len(clauses)), result) is not None:
        raise ListPromiseError("the combined word fails an input clause")
    return result


def odd_list_from_worlds(clauses, worlds, query):
    """Each world supplies one raw assignment per copy."""
    return tuple(sorted(parity_set(
        sum(word[abs(lit)] << (3*j + i)
            for j, (word, row) in enumerate(zip(world, query))
            for i, lit in enumerate(clauses[row]))
        for world in worlds
    )))


def three_worlds_from_signed_triples(clauses):
    """Recognize gauged monochromatic rows whose overlap pairs propagate a coloring."""
    adjacent = defaultdict(list)
    at_pair = defaultdict(set)
    for row in clauses:
        sites = tuple(sorted(abs(lit) for lit in row))
        if len(sites) != 3 or len(set(sites)) != 3 or sites[0] <= 0:
            raise ValueError("expected proper ternary rows")
        for left, right in combinations(row, 2):
            delta = int((left < 0) != (right < 0))
            adjacent[abs(left)].append((abs(right), delta))
            adjacent[abs(right)].append((abs(left), delta))
        for pair in combinations(sites, 2):
            at_pair[pair].add(sites)

    gauge = {}
    colors = {}
    for component in clauses_by_component(clauses):
        first = tuple(sorted(abs(lit) for lit in clauses[component[0]]))
        gauge[first[0]] = 0
        pending = [first[0]]
        while pending:
            v = pending.pop()
            for w, difference in adjacent[v]:
                value = gauge[v] ^ difference
                if w not in gauge:
                    gauge[w] = value
                    pending.append(w)
                elif gauge[w] != value:
                    return None

        colors.update(zip(first, range(3)))
        pending_scopes = [first]
        seen = {first}
        while pending_scopes:
            scope = pending_scopes.pop()
            if set(colors[v] for v in scope) != {0, 1, 2}:
                return None
            for pair in combinations(scope, 2):
                missing = 3 - colors[pair[0]] - colors[pair[1]]
                for neighbor in at_pair[pair]:
                    if neighbor in seen:
                        continue
                    last = next(v for v in neighbor if v not in pair)
                    if colors.setdefault(last, missing) != missing:
                        return None
                    seen.add(neighbor)
                    pending_scopes.append(neighbor)
        if any(tuple(sorted(abs(lit) for lit in clauses[i])) not in seen for i in component):
            return None

    worlds = tuple({v: gauge[v] ^ (colors[v] != h) for v in gauge} for h in range(3))
    if any(failing_clause(clauses, range(len(clauses)), w) is not None for w in worlds):
        raise AssertionError("the recovered words must satisfy every signed clause")
    return gauge, worlds
