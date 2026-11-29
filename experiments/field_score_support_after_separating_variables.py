"""Count the projective activities giving a nonzero Boolean witness score."""

from collections import Counter
from fractions import Fraction
from itertools import product

from product_witness_field_queries import projective_point, witness_score


def _true(rows, assignment):
    return all(any(assignment[abs(lit)] == (lit > 0) for lit in row) for row in rows)


def _word_assignment(names, word):
    return {site: (word >> i) & 1 for i, site in enumerate(names)}


def _components(outside, rows):
    adjacent = {name: set() for name in outside}
    for row in rows:
        local = [abs(lit) for lit in row if abs(lit) in outside]
        if local:
            adjacent[local[0]].update(local[1:])
            for name in local[1:]:
                adjacent[name].add(local[0])
    owner = {}
    groups = []
    for name in sorted(outside):
        if name in owner:
            continue
        pending = [name]
        owner[name] = len(groups)
        group = []
        while pending:
            current = pending.pop()
            group.append(current)
            for neighbor in adjacent[current]:
                if neighbor not in owner:
                    owner[neighbor] = len(groups)
                    pending.append(neighbor)
        groups.append(sorted(group))
    buckets = [[] for _ in groups]
    hub_rows = []
    for row in rows:
        index = next((owner[abs(lit)] for lit in row if abs(lit) in owner), None)
        (hub_rows if index is None else buckets[index]).append(row)
    return hub_rows, zip(groups, buckets)


def separator_support(nvars, clauses, separator, field):
    """Exact survival probability for 1-based signed rows and a supplied cutset.

    Enumerates activities inside each residual component. Across components
    it stores multiplicities of boundary tables up to a common nonzero scale.
    """
    if nvars < 0:
        raise ValueError("negative variable count")
    names = set(range(1, nvars + 1))
    hubs = tuple(separator)
    if len(hubs) != len(set(hubs)) or not set(hubs) <= names:
        raise ValueError("invalid separator")
    rows = []
    for clause in clauses:
        literals = set(clause)
        if any(abs(lit) not in names for lit in literals):
            raise ValueError("literal outside the named sites")
        if any(-lit in literals for lit in literals):
            continue
        rows.append(tuple(sorted(literals)))

    points = [projective_point(index, field) for index in range(field.q + 1)]
    inverse = [0] + [field.power(value, field.q - 2) for value in range(1, field.q)]

    def ray(table):
        pivot = next((entry for entry in table if entry), 0)
        if pivot:
            return tuple(field.table[inverse[pivot]][entry] for entry in table)
        return ()

    hub_rows, groups = _components(names.difference(hubs), rows)
    hub_words = [_word_assignment(hubs, word) for word in range(1 << len(hubs))]
    initial = ray(tuple(int(_true(hub_rows, bits)) for bits in hub_words))
    if not initial:
        return Fraction(0)
    counts = Counter({initial: 1})
    for group, local_rows in groups:
        assignments = [_word_assignment(group, word) for word in range(1 << len(group))]
        legal = [[word for word, bits in enumerate(assignments) if _true(local_rows, bits | hub)]
                 for hub in hub_words]
        local_counts = Counter()
        for activities in product(points, repeat=len(group)):
            key = ray(tuple(witness_score(field, words, activities) for words in legal))
            if key:
                local_counts[key] += 1
        merged = Counter()
        for left, left_count in counts.items():
            for right, right_count in local_counts.items():
                key = ray(tuple(field.table[x][y] for x, y in zip(left, right)))
                if key:
                    merged[key] += left_count * right_count
        counts = merged
        if not counts:
            return Fraction(0)

    surviving = 0
    for activities in product(points, repeat=len(hubs)):
        terms = [1]
        for zero, one in activities:
            terms = ([field.table[x][zero] for x in terms]
                     + [field.table[x][one] for x in terms])
        for table, multiplicity in counts.items():
            value = 0
            for entry, term in zip(table, terms):
                value ^= field.table[entry][term]
            if value:
                surviving += multiplicity
    return Fraction(surviving, len(points) ** nvars)
