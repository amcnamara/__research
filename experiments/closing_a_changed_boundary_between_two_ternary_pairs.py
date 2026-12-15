"""One extra segment can join paths without enumerating every matching value."""

from collections import defaultdict
from functools import partial

from reading_separate_ternary_choices_across_multiple_strips import connect, solve
from retaining_a_matching_of_requested_ternary_colours import read as acquire


def without(table, fixed):
    overlap = table[0].keys() & fixed.keys()
    if not overlap:
        return table
    return [
        {e: t for e, t in row.items() if e not in overlap}
        for row in table
        if all(row[e] == fixed[e] for e in overlap)
    ]


def one_segment(tables, log):
    by = defaultdict(list)
    for i, T in enumerate(tables):
        for e in T[0]:
            by[e].append(i)
    adj = [set() for _ in tables]
    for i, j in by.values():
        adj[i].add(j)
        adj[j].add(i)
    high = [i for i, N in enumerate(adj) if len(N) > 2]
    if not high:
        return connect(tables, log)
    if len(high) > 1:
        return
    j = high[0]
    count = 0
    for fixed in tables[j]:
        rest = []
        for i, table in enumerate(tables):
            if i == j:
                continue
            T = without(table, fixed)
            if not T:
                break
            if T[0]:
                rest.append(T)
        else:
            count += 1
            ans = connect(rest, log)
            assert ans is not None
            if ans is not False:
                log.append(("segment", len(adj[j]), len(tables[j]), count))
                return fixed | ans
    log.append(("excluded", len(adj[j]), len(tables[j]), count))
    return False


def read(C, J, log=None, cap=8):
    return acquire(C, J, log, cap, backend=partial(solve, join=one_segment))
