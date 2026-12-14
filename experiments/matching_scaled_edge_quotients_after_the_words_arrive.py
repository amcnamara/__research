"""Choose a batch of left-edge questions after reading the supplied words."""

from collections import Counter
from dataclasses import dataclass

from reading_a_coloring_from_scaled_demand_quotients import ordered


def budget(n):
    if n < 12:
        raise ValueError("missing twelve-clique")
    if n <= 15:
        return (4, 5, 5, 6)[n-12]
    r = 2*(n-12)//3
    return max(r, 4+(r+1)//2)


def classes(arm, vertices):
    groups = [[v for v in vertices if arm.values[v] == a] for a in range(3)]
    return sorted(groups, key=len, reverse=True)


def plan(arm):
    """Return (type, left label, universal or homogeneous value, other value)."""
    u, w = arm.universal, arm.other
    major, a, b = classes(arm, u)
    if len(major) > 5:
        return None
    bulk, r, s = classes(arm, w)
    if sum(bool(x) for x in (bulk, r, s)) > 15-len(u):
        return None
    labels = {edge: i for i, edge in arm.edges.items()}
    values = arm.values
    requests = []

    def ask(tag, i, j):
        requests.append((tag, labels[ordered(i, j)], values[i], values[j]))

    for x in (r+s or list(w[:1])):
        # Use already-paid contacts to remove odd classes first.
        group = next((g for g in (a, b) if len(g) % 2), a or b)
        ask("contact", group.pop() if group else u[0], x)
    anchor = None
    for group in (a, b):
        while len(group) >= 2:
            anchor, other = group.pop(), group.pop()
            ask("pair", anchor, other)
    for group in (a, b):
        if group:
            if w:
                ask("contact", group.pop(), bulk[0])
            else:
                if anchor is None:
                    raise ValueError("no previously colored pair")
                ask("attach", group.pop(), anchor)
    if len(requests) > budget(len(values)):
        raise ValueError("excess matching cost")
    return values[major[0]], values[bulk[0]] if bulk else 0, requests


@dataclass(frozen=True)
class Colored:
    queries: int
    joint: tuple
    vertices: tuple
    edges: tuple
    colors: tuple


def after(left, right, counterpart):
    """Return a verified coloring in the right chart or None, given true matches."""
    if not left.free or not right.free:
        return None
    if (len(left.universal), len(left.other)) != (len(right.universal), len(right.other)):
        raise ValueError("disagreeing types")
    prepared = plan(left)
    if prepared is None:
        return None
    default_u, default_w, batch = prepared
    learned = {}

    def assign(i, c):
        if learned.setdefault(i, c) != c:
            raise ValueError("inconsistent labels")

    for tag, name, ca, cb in batch:
        i, j = right.edges[counterpart(name)]
        if tag == "contact":
            if i not in right.universal:
                i, j = j, i
            if i not in right.universal or j not in right.other:
                raise ValueError("not a contact")
            assign(i, ca)
            assign(j, cb)
        elif tag == "pair":
            if ca != cb:
                raise ValueError("not homogeneous")
            assign(i, ca)
            assign(j, ca)
        else:
            if (i in learned) == (j in learned):
                raise ValueError("attachment must hit one known endpoint")
            if i in learned:
                i, j = j, i
            assign(i, ca)
            assign(j, cb)
    transferred = tuple(learned.get(i, default_u if i in right.universal else default_w)
                        for i in range(len(right.values)))
    if Counter(transferred) != Counter(left.values):
        raise ValueError("wrong given word")
    joint = tuple(zip(transferred, right.values))
    if any(joint[i] == joint[j] for i, j in right.edges.values()):
        return None
    vertices = tuple(i for i in range(len(joint)) if i not in right.universal[:12])
    edges = tuple((u, v) for u, v in right.edges.values() if u in vertices and v in vertices)
    palette = sorted({joint[i] for i in vertices})
    names = {v: palette.index(joint[v]) for v in vertices}
    if len(palette) > 3 or any(names[u] == names[v] for u, v in edges):
        raise ValueError("inconsistent three-coloring")
    return Colored(len(batch), joint, vertices, edges, tuple(names[v] for v in vertices))
