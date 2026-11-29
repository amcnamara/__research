"""Odd-walk witnesses and finite controls for pairs of complete physical queries."""

from collections import Counter, defaultdict
from fractions import Fraction

from masked_gibbs_bits_on_a_common_query_distribution import MaskedParityPrint


def verify_odd_tapes(draw, walk):
    """Return the certified label, or None if the supplied tapes do not close."""
    if len(walk) % 2 == 0:
        return None
    first = previous = None
    label = 0
    for position, (tape, reverse) in enumerate(walk):
        left, right, pad = draw(tape)
        if reverse:
            left, right = right, left
        if position == 0:
            first = left
        elif previous != left:
            return None
        previous = right
        label ^= pad
    return label if previous == first else None


def short_walk_or_cut(edges, denominator=12):
    """On an explicit multigraph, return an odd tape walk or a high-weight cut.

    One list entry is one equiprobable sampling tape. Opposite directions,
    parallel tapes and self-loops are retained. Vertex incidences count both
    ends of a loop. Only this finite construction needs the entire table.
    """
    if not edges or type(denominator) is not int or denominator < 1:
        raise ValueError("a nonempty tape table and positive denominator are required")
    adjacent = defaultdict(list)
    for tape, (left, right, _) in enumerate(edges):
        adjacent[left].append((right, tape, False))
        adjacent[right].append((left, tape, True))

    remaining = set(adjacent)
    color = {}
    while remaining:
        root = min(remaining)
        depth = {root: 0}
        parent = {}
        frontier = [root]
        mass = len(adjacent[root])
        while frontier:
            new = {}
            for v in frontier:
                for w, tape, reverse in adjacent[v]:
                    if w in remaining and w not in depth and w not in new:
                        new[w] = v, tape, reverse
            growth = sum(len(adjacent[w]) for w in new)
            if denominator * growth <= mass:
                break
            for w, (v, tape, reverse) in new.items():
                depth[w] = depth[v] + 1
                parent[w] = v, tape, reverse
            frontier = list(new)
            mass += growth

        def path_to(w):
            path = []
            while w != root:
                w, tape, reverse = parent[w]
                path.append((tape, reverse))
            return list(reversed(path))

        for v in depth:
            for w, tape, reverse in adjacent[v]:
                if w in depth and (depth[v] - depth[w]) % 2 == 0:
                    back = [(i, not direction) for i, direction in reversed(path_to(w))]
                    return path_to(v) + [(tape, reverse)] + back, None
        color.update((v, d % 2) for v, d in depth.items())
        remaining.difference_update(depth)
    return None, color


def attacks_on_cut(edges, color, evaluation_mass):
    """Give the lighter color and a deterministic budget-one-third subset."""
    sides = [{v for v in color if color[v] == c} for c in (0, 1)]
    light = min(sides, key=lambda side: sum(evaluation_mass.get(v, 0) for v in side))
    crossing = Counter()
    for u, v, _ in edges:
        if color[u] != color[v]:
            crossing[u if u in light else v] += 1
    free = {v for v in light if evaluation_mass.get(v, 0) == 0}
    ordered = sorted(light - free,
                     key=lambda v: crossing[v] / Fraction(evaluation_mass[v]), reverse=True)
    used = Fraction(0)
    chosen = free.copy()
    for v in ordered:
        if used + evaluation_mass[v] > Fraction(1, 3):
            break
        chosen.add(v)
        used += evaluation_mass[v]
    return light, chosen


class PhysicalParityWalk:
    """Tag a pair of independently masked parity packets by private helper signs."""

    def __init__(self, copies, tag_bits, decorated):
        self.printing = MaskedParityPrint(copies, tag_bits, decorated)

    def step(self, x, n, current, noise, next_tag):
        a, b, _ = current
        c, d = noise
        # Attach the two raw half parities to different packets. Neither enters the pad.
        shifted, _ = self.printing.encode(x, n, a ^ c, b ^ d, next_tag)
        return current, shifted, 1 ^ c ^ d
