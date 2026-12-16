"""Use the actual list of clauses, including which triples occur together.

Individual names use the ordinary one-based Boolean convention. The public
eligibility graph uses r1854's zero-based convention. All outputs are checked.
"""

from collections import Counter, defaultdict
from itertools import product

from choosing_one_safe_pair_from_the_signed_occurrence_graph import reduced, trial
from implication_pair_selection import solve_binary


def parse(F):
    counts = Counter(u for C in F for u in C)
    sites = set(map(abs, counts))
    sign = {x: 1 if counts[x] <= counts[-x] else -1 for x in sites}
    groups = []
    negative = []
    for C in F:
        if len(C) != 3:
            return
        if all(x * sign[abs(x)] > 0 for x in C):
            groups.append(tuple(sorted(C)))
        elif all(x * sign[abs(x)] < 0 for x in C):
            negative.append(tuple(-x for x in C))
        else:
            return
    owner = {x: i for i, t in enumerate(groups) for x in t}
    if not groups or 3 * len(groups) != len(owner) or len(owner) != len(sites):
        return
    tables = defaultdict(list)
    for C in negative:
        if not all(x in owner for x in C):
            return
        a = tuple(sorted(C, key=owner.get))
        tables[tuple(map(owner.get, a))].append(a)
    links = defaultdict(set)
    blocks = []
    for ids, tuples in tables.items():
        if len(set(ids)) != 3 or len(tuples) != 4:
            return
        ab = tuple(tuple(sorted(set(c))) for c in zip(*tuples, strict=True))
        if any(len(x) != 2 for x in ab):
            return
        # An observed tuple marks the forbidden parity in sorted order.
        t = tuples[0]
        forbidden = sum(x.index(y) for x, y in zip(ab, t, strict=True)) % 2
        expected = {
            tuple(x[j] for x, j in zip(ab, bits, strict=True))
            for bits in product((0, 1), repeat=3)
            if sum(bits) % 2 == forbidden
        }
        if set(tuples) != expected:
            return
        for a in ab:
            links[a].update(ab)
        blocks.append((ids, ab, set(tuples)))
    parts = []
    seen = set()
    for a in links:
        if a in seen:
            continue
        stack = [a]
        comp = {}
        while stack:
            t = stack.pop()
            if t in seen:
                continue
            seen.add(t)
            i = owner[t[0]]
            if i in comp:
                return
            comp[i] = next(x for x in groups[i] if x not in t)
            stack.extend(links[t] - seen)
        if len(comp) != len(groups):
            return
        parts.append(comp)
    if len(parts) != 3:
        return
    return groups, blocks, parts


def estimate(groups, blocks, reference):
    calls = Counter()
    lost = Counter()
    for ids, pairs, forbidden in blocks:
        word = tuple(reference[i] for i in ids)
        if any(x not in p for x, p in zip(word, pairs, strict=True)):
            continue
        calls.update(pairs)
        if word in forbidden:
            lost.update(pairs)
    free = set()
    for i, G in enumerate(groups):
        a = reference[i]
        for x in G:
            if x != a:
                key = tuple(sorted((x, a)))
                if 2 * lost[key] > calls[key]:
                    free.add(i)
    return free


def finish(H, F, A, groups, reference, free):
    values = {}
    for i, G in enumerate(groups):
        for x in G:
            if i not in free or x == reference[i]:
                values[abs(x)] = int((x == reference[i] and i not in free) ^ (x < 0))
    binary = list(A)
    for C in F:
        if any(values.get(abs(x)) == (x > 0) for x in C):
            continue
        row = tuple(x for x in C if abs(x) not in values)
        if not 1 <= len(row) <= 2:
            return
        binary.append((row[0], row[-1]))
    sol = solve_binary(H, binary, [i if b else -i for i, b in values.items()])
    if sol is not None:
        y = {i: int(i in sol) for i in range(1, H + 1)}
        assert trial(y, F, A)
        return y


def recover_word(H, rows, history, log=None):
    F = reduced(rows)
    A = list(history)
    model = parse(F)
    if not model:
        return
    groups, blocks, parts = model
    for reference in parts:
        free = estimate(groups, blocks, reference)
        y = finish(H, F, A, groups, reference, free)
        if log is not None:
            log.append((len(free), y is not None))
        if y:
            return y


def decoded(H, rows, history, eligible, log=None):
    A = [((1 - 2 * u) * (i + 1), (1 - 2 * v) * (j + 1)) for i, j, u, v in history]
    y = recover_word(H, rows, A, log)
    if y and eligible:
        i, j = next(iter(eligible))
        return i, j, 1 - y[i + 1], y[j + 1]


def as_given(D, Z, J, table, eligible, tuples, earlier):
    from keeping_one_unseen_release_in_the_ternary_strip import identify
    from recovering_the_clause_matrix_of_a_single_ternary_strip import recover

    R = recover(D)
    if not R or not (data := identify(R.program)) or data[1]:
        return
    back = {v: k for k, v in table.items()}
    M = data[0].M
    return decoded(M.h, M.rows, [back[a] for a in J], eligible)
