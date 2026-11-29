"""Regular signed sources, critical-clause peeling, and attachment to a gap source."""

from collections import defaultdict, deque
from functools import cache
from itertools import product

from two_literal_priorities_on_ordinary_covers import occurrences, priority_pairs, selected_pair


def cyclic_templates(kind):
    if kind == "linear":
        return 31, (((0, 4, 24), 2), ((0, 8, 17), 2), ((0, 12, 10), 0),
                    ((0, 16, 3), -1), ((0, 1, 6), -1))
    if kind == "successor":
        return 17, (((0, 1, 2), 0),) + tuple(
            ((0, a, a + b), -1) for a, b in product((2, 3, 4), repeat=2))
    raise ValueError("unknown cyclic guard")


def cyclic_cells(copies, kind="linear"):
    if copies < 1:
        raise ValueError("expected at least one cell")
    size, types = cyclic_templates(kind)
    rows = []
    for cell in range(copies):
        for j, (offsets, owner) in enumerate(types):
            for start in range(size):
                row = []
                for port, shift in enumerate(offsets):
                    target = (cell + 1) % copies if (j == len(types) - 1 and start == 0 and port == 2) else cell
                    site = size * target + (start + shift) % size + 1
                    row.append(-site if owner == -1 or port == owner else site)
                rows.append(tuple(row))
    return tuple(rows)


def critical_rows(rows, word):
    names = occurrences(rows)
    if word.keys() != names.keys() or any(b not in (0, 1) for b in word.values()):
        raise ValueError("expected a complete Boolean source word")
    critical = []
    for index, row in enumerate(rows):
        true = [abs(v) for v in row if word[abs(v)] == (v > 0)]
        if not true:
            raise ValueError("the specified word violates a source clause")
        if len(true) == 1:
            owner = true[0]
            others = tuple(abs(v) for v in row if abs(v) != owner)
            critical.append((index, owner, others))
    return critical


def peel_priority(rows, word, exceptions=()):
    """Remove owners with no wholly remaining critical row outside the supplied exceptions."""
    exceptions = set(exceptions)
    if any(not 0 <= j < len(rows) for j in exceptions):
        raise ValueError("a row exception lies outside the source")
    active = {}
    reverse = defaultdict(list)
    pending = dict.fromkeys(word, 0)
    for row, owner, peers in critical_rows(rows, word):
        if row not in exceptions:
            active[row] = owner
            pending[owner] += 1
            for peer in peers:
                reverse[peer].append(row)
    ready = deque(v for v, count in pending.items() if count == 0)
    order = []
    while ready:
        v = ready.popleft()
        order.append(v)
        for row in reverse[v]:
            owner = active.pop(row, None)
            if owner is not None:
                pending[owner] -= 1
                if pending[owner] == 0:
                    ready.append(owner)
    return tuple(order), frozenset(word.keys() - set(order))


def repair_projection(rows, word, order):
    critical_rows(rows, word)
    binary = list(priority_pairs(rows, order))
    edits = []
    for i, (row, pair) in enumerate(zip(rows, binary)):
        if not any(word[abs(v)] == (v > 0) for v in pair):
            false_site = next(abs(v) for v in row if word[abs(v)] != (v > 0))
            binary[i] = selected_pair(row, false_site)
            edits.append(i)
    return tuple(binary), tuple(edits)


def bounded_exception_order(rows, word, budget, first):
    """Search all orders beginning at first, inserting every available zero-cost owner."""
    names = tuple(sorted(word))
    index = {v: i for i, v in enumerate(names)}
    if first not in index or budget < 0:
        raise ValueError("expected a first site and a nonnegative exception budget")
    owned = [[] for _ in names]
    for _, v, peers in critical_rows(rows, word):
        owned[index[v]].append(sum(1 << index[w] for w in peers))
    full = (1 << len(names)) - 1

    def free_closure(mask):
        added = []
        while True:
            old = mask
            for i, rules in enumerate(owned):
                if not mask >> i & 1 and all(mask & pair for pair in rules):
                    mask |= 1 << i
                    added.append(i)
            if mask == old:
                return mask, tuple(added)

    @cache
    def search(mask, remaining):
        if mask == full:
            return ()
        for i, rules in enumerate(owned):
            if mask >> i & 1:
                continue
            cost = sum(not (mask & pair) for pair in rules)
            if cost <= remaining:
                new, free = free_closure(mask | (1 << i))
                tail = search(new, remaining - cost)
                if tail is not None:
                    return (i,) + free + tail
        return None

    start = index[first]
    if len(owned[start]) > budget:
        return None, 0
    state, free = free_closure(1 << start)
    tail = search(state, budget - len(owned[start]))
    count = search.cache_info().currsize
    if tail is None:
        return None, count
    return tuple(names[j] for j in (start,) + free + tail), count


def attach_guards(source, guard, copies=None):
    """Add a chain of disjoint intact guards through fresh three-literal bridges."""
    source = tuple(source)
    names = tuple(sorted(occurrences(guard)))
    old = occurrences(source)
    if copies is None:
        copies = len(source) // (9 * (len(guard) + 1))
    if copies < 0:
        raise ValueError("expected a nonnegative number of guards")
    rows = list(source)
    cursor, previous = max(old), min(old)
    regions = []
    for _ in range(copies):
        mapping = {v: cursor + i for i, v in enumerate(names, 1)}
        cursor += len(names) + 1
        local = tuple(tuple(mapping[abs(v)] * (1 if v > 0 else -1) for v in row) for row in guard)
        rows.extend(local)
        rows.append((-mapping[names[0]], previous, cursor))
        previous = mapping[names[-1]]
        regions.append(local)
    return tuple(rows), tuple(regions)
