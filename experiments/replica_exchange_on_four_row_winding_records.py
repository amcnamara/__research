"""Transport one trivial-sector draw by exchanging edges with a twisted replica."""

from random import SystemRandom

from directed_walls_on_the_cold_torus import PeriodicStrip, lift_columns
from straight_walls_on_the_cold_torus import column_defects


def pinned(cols):
    return tuple(c ^ (15 if cols[0] & 1 else 0) for c in cols)


def minimum_disagreement_cycle(difference):
    """Shortest full winding correction using only differing physical axis edges."""
    width = len(difference)
    if width < 3 or any(x not in range(16) for x in difference):
        raise ValueError("expected at least three four-bit columns")
    masks = [column_defects(x, 1) for x in difference]
    legal = [[c for c in range(16) if not (column_defects(c, 1) & ~mask)] for mask in masks]
    vertical = [column_defects(c, 1).bit_count() for c in range(16)]
    best_cost, result = 8*width+1, None
    for root in legal[0]:
        if root & 1:
            continue
        costs = {root: 0}
        parents = []
        for j, before in enumerate(difference):
            after = difference[(j+1) % width]
            choices = (root,) if j+1 == width else legal[j+1]
            following, previous = {}, {}
            for c, old_cost in costs.items():
                for new in choices:
                    move = c ^ new
                    if move & ~(before^after):
                        continue
                    price = old_cost+vertical[c]+move.bit_count()
                    if price < following.get(new, best_cost):
                        following[new] = price
                        previous[new] = c
            costs = following
            parents.append(previous)
        if root in costs and costs[root] < best_cost:
            best_cost = costs[root]
            end = root
            reversed_cols = []
            for previous in reversed(parents):
                end = previous[end]
                reversed_cols.append(end)
            result = tuple(reversed(reversed_cols))
    assert result is not None
    return result


def exchange(source, auxiliary):
    """Return the new trivial replica and the twisted result coupled to source."""
    if len(source) != len(auxiliary):
        raise ValueError("replica widths differ")
    source, auxiliary = pinned(source), pinned(auxiliary)
    delta = tuple(s^x for s, x in zip(source, auxiliary))
    change = minimum_disagreement_cycle(delta)
    return (tuple(x^c for x, c in zip(auxiliary, change)),
            tuple(s^c for s, c in zip(source, change)))


class WindingReplicaEditor:
    def __init__(self, width, activity):
        self.source = PeriodicStrip(width, activity, "trivial")
        self.target = PeriodicStrip(width, activity, "target")

    def edit(self, source, rng=None):
        rng = SystemRandom() if rng is None else rng
        if len(source) != self.source.width or any(c not in range(16) for c in source):
            raise ValueError("expected one full trivial-sector source")
        _, result = exchange(source, self.target.draw(rng))
        return result

    def draw_native(self, model, rng=None):
        rng = SystemRandom() if rng is None else rng
        source = self.source.draw(rng)
        result = self.edit(source, rng)
        return source, result, lift_columns(model, result, rng)
