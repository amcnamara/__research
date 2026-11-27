"""Exact controls for the retained-pair reduction from multicolored Clique."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from three_hole_augmentations import two_sat


def switch_source(sizes, edges):
    n = 0
    rows, s_lists, y_lists, transitions = [], [], [], {}
    for a, length in enumerate(sizes):
        s = list(range(n+1, n+length+2))
        y = list(range(s[-1]+1, s[-1]+length+1))
        n = y[-1]
        s_lists.append(s)
        y_lists.append(y)
        rows.extend([(-s[0],), (s[-1],)])
        for j, mark in enumerate(y):
            lo, hi = s[j:j+2]
            transitions[a, j] = len(rows)
            rows.extend([(lo, -hi, mark), (-lo, hi), (-mark, -lo), (-mark, hi)])
    for a, b in combinations(range(len(sizes)), 2):
        for i, j in product(range(sizes[a]), range(sizes[b])):
            if (a, i, b, j) not in edges:
                rows.append((-y_lists[a][i], -y_lists[b][j]))
    return rows, s_lists, y_lists, transitions


def compile_rows(source):
    copies, output, zero_sites, locations = defaultdict(list), [], set(), {}
    n = 0
    primaries = []
    for row in source:
        ports = []
        for literal in row:
            n += 1
            copies[abs(literal)].append(n)
            ports.append(n if literal > 0 else -n)
        primaries.append(tuple(ports))
    wires = list(primaries)
    for sites in copies.values():
        if len(sites) >= 2:
            wires.extend((-x, y) for x, y in zip(sites, sites[1:]+sites[:1]))
    for index, row in enumerate(wires):
        locations[index] = len(output)
        if len(row) == 3:
            output.append(row)
            continue
        pin = tuple(range(n+1, n+4))
        n += 3
        zero_sites.update(pin)
        output.append(row+pin[:3-len(row)])
        for f in range(1, 8):
            lits = tuple(-site if f & (1 << i) else site for i, site in enumerate(pin))
            marked = sorted(lits, key=lambda v: v > 0)
            output.append(tuple(marked))
    return output, locations, copies, zero_sites, n


def literals_hold(row, word):
    return any((abs(lit) in word) == (lit > 0) for lit in row)


def project(word, copies):
    return {site for old, ports in copies.items() if old in word for site in ports}


def all_models(rows, variables, pins):
    # Signed unit propagation with branching on any remaining logical variable.
    # Exhausting each private pin table independently justifies the initial zeros.
    def visit(values):
        while True:
            inferred = []
            for row in rows:
                undecided = [v for v in row if abs(v) not in values]
                if any((values[abs(v)] == (v > 0)) for v in row if abs(v) in values):
                    continue
                if not undecided:
                    return
                if len(undecided) == 1:
                    inferred.append(undecided[0])
            if not inferred:
                break
            for lit in inferred:
                i, value = abs(lit), lit > 0
                if i in values and values[i] != value:
                    return
                values[i] = value
        if len(values) == variables:
            yield frozenset(i for i, value in values.items() if value)
            return
        i = next(i for i in range(1, variables+1) if i not in values)
        for v in (False, True):
            yield from visit({**values, i: v})
    yield from visit({i: False for i in pins})


def slice_word(rows, n, missed):
    pairs = []
    for j, (a, b, c) in enumerate(rows):
        if j in missed:
            pairs.extend([(-a, -a), (-b, -b), (c, c)])
        else:
            pairs.append((a, b))
    return two_sat(n, pairs)


def colored_checks():
    rng = Random(907)
    cases = assignments = slices = certificates = 0
    for sizes, count in [((2, 2), 16), ((2, 2, 1), 18), ((2, 2, 2), 16)]:
        slots = [(a, i, b, j) for a, b in combinations(range(len(sizes)), 2)
                 for i, j in product(range(sizes[a]), range(sizes[b]))]
        masks = list(range(count)) if len(slots) == 4 else [
            0, (1 << len(slots))-1]+[rng.randrange(1 << len(slots)) for _ in range(count-2)]
        for mask in masks:
            edges = {edge for i, edge in enumerate(slots) if mask & (1 << i)}
            source, ss, ys, transitions = switch_source(sizes, edges)
            rows, where, copies, pins, n = compile_rows(source)
            assert all(len({abs(v) for v in row}) == 3 for row in rows)
            assert max(Counter(abs(v) for row in rows for v in row).values()) <= 8
            expected = set()
            for selection in product(*(range(x) for x in sizes)):
                legal = all((a, selection[a], b, selection[b]) in edges
                            for a, b in combinations(range(len(sizes)), 2))
                old = set()
                missed = set()
                for a, i in enumerate(selection):
                    old.update(ss[a][i+1:])
                    missed.add(where[transitions[a, i]])
                partial = project(old, copies)
                actual_misses = {j for j, row in enumerate(rows) if not literals_hold(row[:2], partial)}
                assert actual_misses == missed and len(missed) == len(sizes)
                assert {j for j, row in enumerate(rows) if not literals_hold(row, partial)} == missed
                certificates += 1
                for a, i in enumerate(selection):
                    old.add(ys[a][i])
                lifted = frozenset(project(old, copies))
                assert all(literals_hold(row, lifted) for row in rows) == legal
                obtained = slice_word(rows, n, missed)
                assert (obtained is not None) == legal
                if legal:
                    assert obtained == lifted
                    expected.add(lifted)
                slices += 1
            physical = set(all_models(rows, n, pins))
            assert physical == expected
            for w in physical:
                assert sum(not literals_hold(row[:2], w) for row in rows) == len(sizes)
            assignments += len(physical)
            cases += 1
    return cases, assignments, slices, certificates


def exhaustive_small():
    rng = Random(113)
    subset_checks = known_checks = 0
    for _ in range(18):
        n = 4
        rows = []
        for _ in range(5):
            sites = rng.sample(range(1, n+1), 3)
            rows.append(tuple(x if rng.randrange(2) else -x for x in sites))
        truths = {}
        for bits in product((False, True), repeat=n):
            w = {i+1 for i, b in enumerate(bits) if b}
            if all(literals_hold(row, w) for row in rows):
                miss = frozenset(j for j, row in enumerate(rows) if not literals_hold(row[:2], w))
                truths.setdefault(miss, []).append(w)
        results = {}
        for k in range(4):
            for guess in combinations(range(len(rows)), k):
                miss = frozenset(guess)
                w = slice_word(rows, n, miss)
                assert (w is not None) == (miss in truths)
                assert w is None or w in truths[miss]
                results[miss] = w is not None
                subset_checks += 1
        for s in combinations(range(len(rows)), 3):
            superset = set(s)
            assert any(ok and e <= superset for e, ok in results.items()) == any(
                e <= superset for e in truths)
            known_checks += 1
    pin_rows, _, _, pin, n = compile_rows([(1,)])
    for bits in product((False, True), repeat=len(pin)):
        word = {v for v, bit in zip(sorted(pin), bits) if bit}
        assert all(literals_hold(row, word) for row in pin_rows[1:]) == (not any(bits))
        assert all(literals_hold(row[:2], word) for row in pin_rows[1:]) == (not any(bits))
    return subset_checks, known_checks


if __name__ == "__main__":
    graphs, words, slices, no_gap = colored_checks()
    unknown, known = exhaustive_small()
    print(f"Verified {graphs} proper bounded-occurrence images, {words} exact clique lifts, "
          f"{slices} selected-switch 2SAT slices and {no_gap} optimal retained-pair certificates.")
    print(f"Verified {unknown} arbitrary exception guesses, {known} supplied supersets "
          "and all eight private-pin assignments.")
