"""Compile a proper ternary source into genuine small-component zero tests."""

from collections import defaultdict
from dataclasses import dataclass


def host_clause(row, d, e, weight=1):
    a, b, z = row
    return [(a, b, d), (-d, z)]*weight + [(-d, e), (-e, z), (-e, z, a)]


def nand_output(first, second, output):
    return [(first, output), (second, output), (-first, -second, -output)]


@dataclass
class ProjectedSource:
    original: tuple
    old_names: tuple
    interfaces: tuple
    clauses: list

    def optimal_interface(self, old_word):
        by_name = dict(zip(self.old_names, old_word, strict=True))
        values = dict(enumerate(old_word, 1))
        for row, (guard, padding) in zip(self.original, self.interfaces):
            a, b, _ = row
            values[guard] = int(not (by_name[abs(a)] ^ (a < 0) or by_name[abs(b)] ^ (b < 0)))
            values[padding] = 0
        return values


def compile_source(clauses):
    clauses = tuple(tuple(row) for row in clauses)
    old = tuple(sorted({abs(v) for row in clauses for v in row}))
    if not clauses or 0 in old or any(len(row) != 3 or len(set(map(abs, row))) != 3 for row in clauses):
        raise ValueError("expected a nonempty proper ternary source")
    # Compact labels do not depend on the largest integer in the printed name space.
    ids = {v: i for i, v in enumerate(old, 1)}
    compact = tuple(tuple(ids[abs(v)] * (1 if v > 0 else -1) for v in row) for row in clauses)
    next_site = len(ids) + 1
    interfaces, tests = [], []
    for a, b, z in compact:
        guard, padding = next_site, next_site+1
        next_site += 2
        interfaces.append((guard, padding))
        tests.extend([(a, b, guard), (-guard, z, padding), (-guard, z, -padding)])
    boundary = list(range(1, next_site))
    rows = []
    for row in tests:
        rows.extend(host_clause(row, next_site, next_site+1))
        next_site += 2
    for first, second in zip(boundary, boundary[1:]+boundary[:1]):
        rows.extend(nand_output(first, second, next_site))
        next_site += 1
    return ProjectedSource(clauses, old, tuple(interfaces), rows)


def round_printed_word(word, fibers, raw_rows, chunk_rows, old_sites):
    """Decode arbitrary printed values by the two explicit occurrence majorities."""
    chunks = {v: int(2*sum(word[i-1] for i in indices) > len(indices)) for v, indices in fibers.items()}
    votes = defaultdict(list)
    for raw, rewritten in zip(raw_rows, chunk_rows):
        for original, local in zip(raw, rewritten):
            votes[abs(original)].append(chunks[abs(local)])
    return tuple(int(2*sum(votes[v]) > len(votes[v])) for v in old_sites)
