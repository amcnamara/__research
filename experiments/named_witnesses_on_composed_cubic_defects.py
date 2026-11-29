"""Recursively certify quaternary-majority bits and find a named odd-charge defect."""

from functools import lru_cache


# Position zero breaks a tie. Each public pattern fixes exactly three children.
PATTERNS = ("*000", "0*01", "001*", "01*0", "*111", "1*01", "101*", "11*0")


def chart_at(height, start, read):
    if height == 0:
        bit = int(read(start))
        return bit, bit
    stride = 4 ** (height - 1)
    children = [chart_at(height - 1, start + j * stride, read) for j in range(4)]
    values = "".join(str(bit) for bit, _ in children)
    for index, pattern in enumerate(PATTERNS):
        if all(a == "*" or a == b for a, b in zip(pattern, values)):
            charts = tuple(chart for mark, (_, chart) in zip(pattern, children) if mark != "*")
            return index // 4, (index, charts)
    raise AssertionError("No public chart for four bits")


def certify_chart(chart, height, start, read):
    """Return the determined bit or None. Reads only the named fixed leaves."""
    if height == 0:
        if type(chart) is not int or chart not in (0, 1):
            return None
        return chart if read(start) == chart else None
    if not isinstance(chart, tuple) or len(chart) != 2:
        return None
    index, children = chart
    if type(index) is not int or index not in range(8):
        return None
    if not isinstance(children, tuple) or len(children) != 3:
        return None
    pattern = PATTERNS[index]
    stride = 4 ** (height - 1)
    required = ((j, int(mark)) for j, mark in enumerate(pattern) if mark != "*")
    for (position, bit), child in zip(required, children):
        if certify_chart(child, height - 1, start + position * stride, read) != bit:
            return None
    return index // 4


def incidence(vertex_count, edges):
    incident = [[] for _ in range(vertex_count)]
    for edge_id, (first, second) in enumerate(edges):
        if first == second:
            raise ValueError("Loops would repeat an edge in a local check")
        incident[first].append(edge_id)
        incident[second].append(edge_id)
    return tuple(map(tuple, incident))


def certify_defect(incident, charge, height, name, read):
    if not isinstance(name, tuple) or len(name) != 2:
        return False
    vertex, charts = name
    if type(vertex) is not int or vertex not in range(len(charge)):
        return False
    if not isinstance(charts, tuple) or len(charts) != len(incident[vertex]):
        return False
    parity = charge[vertex]
    for edge, chart in zip(incident[vertex], charts):
        bit = certify_chart(chart, height, edge * 4 ** height, read)
        if bit is None:
            return False
        parity ^= bit
    return bool(parity)


def find_defect(incident, charge, height, read):
    """Bisect subsets with odd residual charge, then recover all incident charts."""
    if len(charge) != len(incident) or sum(charge) % 2 != 1:
        raise ValueError("An odd total charge is required")

    @lru_cache(None)
    def edge_chart(edge):
        return chart_at(height, edge * 4 ** height, read)

    candidates = tuple(range(len(charge)))
    while len(candidates) > 1:
        half = len(candidates) // 2
        left, right = candidates[:half], candidates[half:]
        boundary = set()
        for vertex in left:
            boundary.symmetric_difference_update(incident[vertex])
        odd = (sum(charge[v] for v in left) + sum(edge_chart(e)[0] for e in boundary)) % 2
        candidates = left if odd else right
    vertex, = candidates
    return vertex, tuple(edge_chart(edge)[1] for edge in incident[vertex])
