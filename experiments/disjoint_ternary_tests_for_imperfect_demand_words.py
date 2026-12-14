"""Local signed tests which work even if the common pin was changed."""

from collections import Counter
from functools import lru_cache
from itertools import product

from crossed_charge_graphs_with_separate_token_pools import module
from shared_demand_sites_in_two_cubic_charge_graphs import holds


def slot_rows(count):
    """Match the 28 clauses with the actual rows, not their owners."""
    g, raw, _ = module(3, count)
    label = {}
    normal = {}
    seen = set()
    for j, e in g.source.items():
        groups = [g.real[3, e], g.shift[3, e]] + [g.real[3, t] for t in g.inc[e[0]] if t != e]
        ids = (j,) + sum(groups, ())
        assert len(ids) == len(set(ids)) == 13 and not seen.intersection(ids)
        seen.update(ids)
        label.update({y: (j, i + 1) for i, y in enumerate(ids)})
        normal[j] = []
    assert 3 not in seen
    for row in raw:
        group = {label.get(abs(y), (None,))[0] for y in row}
        if len(group) == 1 and None not in group:
            n = tuple(sorted(label[abs(y)][1] * (1 if y > 0 else -1) for y in row))
            normal[group.pop()].append(n)
    shapes = {tuple(sorted(r)) for r in normal.values()}
    assert len(shapes) == 1
    return shapes.pop()


@lru_cache(maxsize=1)
def decisions():
    """The index is real, shifted, neighbor one, neighbor two in color order."""
    rows = slot_rows(46)
    assert len(rows) == 28
    for u in range(4, 44):
        assert slot_rows(u) == rows
    costs = Counter()
    table = {}
    flash = 0
    for w in product((0, 1), repeat=12):
        p = dict(enumerate(w, start=2))
        c = tuple(sum(not holds(r, p | {1: b}) for r in rows) for b in range(2))
        a = tuple(
            sum(not holds(r, p | {1: b}) for r in rows if 1 in map(abs, r) or min(r) > 0)
            for b in range(2)
        )
        # Omitting conservation permits a common assignment via several true colors.
        flash += int(a == (0, 0))
        assert c != (0, 0)
        costs[c] += 1
        table[w] = int(c[1] == 0)
    assert flash > 0 and costs[0, 1] == costs[1, 0] == 9
    print(
        "local",
        len(rows),
        len(table),
        costs[0, 1],
        costs[1, 0],
        costs[1, 1],
        "without vertex",
        flash,
    )
    return table


def predict(index, row, col, rep, letter, word):
    """Guess the copy orientation from one of its 135 letters. Return 1 for positive."""
    shape = index.shape[3]
    if not (
        0 <= letter < 135
        and 0 <= rep < shape.copies
        and 0 <= col < index.size
        and 0 <= row < len(index.neutral[3])
    ):
        raise IndexError((row, col, rep, letter))
    pkt, u = divmod(3 + (col * shape.copies + rep) * 135 + letter, 40)
    part, _, before = shape.packet(pkt)
    g, _, _ = module(3, len(part.slots))
    e = list(g.source.values())[u + 3 * bool(pkt)]
    groups = [g.real[3, e], g.shift[3, e]] + [g.real[3, t] for t in g.inc[e[0]] if t != e]
    start = index.start[3] + row * shape.private + before
    bits = tuple(word[start + part.local[x]] for x in sum(groups, ()))
    v = (
        index.public.mask[index.public.pools[col][letter]]
        if letter < 133
        else (-index.last if letter == 133 else index.last)
    )
    # Interpret the nominal literal under this output, even on faulty headers.
    nominal = word[abs(v)] ^ int(v < 0)
    return int(nominal == decisions()[bits])


def lower_costs(index, row, col, word):
    """Simultaneous lower bounds for the actual lost rows, indexed by positive count."""
    x, y = [sum(predict(index, row, col, r, i, word) for i in range(135)) for r in range(2)]
    return x + y, 135 - x + y, 270 - x - y
