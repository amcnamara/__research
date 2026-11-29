"""Assign distinct meter positions and print both physically selectable signs on equality edges."""

from collections import Counter, defaultdict
from itertools import count


def port_layout(site_count, reference, data, *, private_frame):
    """The meter assignments are independent of which original rows are retained."""
    if len(reference) != 59 or len(set(reference)) != 59 or not set(reference) <= set(range(site_count)):
        raise ValueError("expected 59 distinct original reference names")
    sizes = [site_count+128 if j in reference else (80 if private_frame else 160)
             for j in range(site_count)]
    first, cursor = [], 1
    for size in sizes:
        first.append(cursor)
        cursor += size
    used = Counter()
    original = []
    for scope in data:
        if len(scope) != 60 or len(set(scope)) != 60 or not set(scope) <= set(range(site_count)):
            raise ValueError("data rows require sixty distinct original sites")
        physical = []
        for j in scope:
            if used[j] >= 128:
                raise ValueError("the retained data exceed the original degree cap")
            capacity = 2 if private_frame and j not in reference else 1
            physical.append(first[j] + used[j]//capacity)
            used[j] += 1
        original.append(tuple(physical))
    meters = []
    outside = [j for j in range(site_count) if j not in reference]
    for i, j in enumerate(outside):
        local = first[j] + (64 if private_frame else 128)
        meters.append(tuple(first[r]+128+i for r in reference) + (local,))
    return sizes, original, meters


def complete_bipartite_edges(degree):
    """Give K(d,d) an Eulerian orientation, convenient on a one-sign equality chart."""
    if degree % 2:
        raise ValueError("the selected even degree allows a balanced edge orientation")
    for left in range(degree):
        for index in range(degree):
            right = degree + index
            yield (left, right) if (left+index) % 2 else (right, left)


def permutation_edges(size, degree, rng):
    """Count one undirected edge per arrow. A loop adds two to the adjacency diagonal."""
    if degree % 2:
        raise ValueError("the permutation model requires an even degree")
    for _ in range(degree//2):
        destinations = list(range(size))
        rng.shuffle(destinations)
        yield from enumerate(destinations)


def star(pivot, literals):
    if len(literals) != 60 or len({abs(v) for v in literals}) != 60:
        raise ValueError("a pivot has sixty distinct exterior names")
    return [(pivot if i < 30 else -pivot, literals[i], literals[i+1]) for i in range(0, 60, 2)]


def equality_stars(tail, head, dummies, pivots, *, private_frame):
    """Print the shared-dummy edge. Its designated dummy is the first name in dummies."""
    rows = []
    for endpoint, sign in ((tail, 1), (head, -1)):
        literals = [sign*v for v in (endpoint, *dummies)]
        rows.extend(star(next(pivots), literals))
        if private_frame:
            toggled = [lit if i == 1 else -lit for i, lit in enumerate(literals)]
            rows.extend(star(next(pivots), toggled))
    return rows


def balanced_bank(ports, copies_per_target, pivots):
    if copies_per_target < 2 or copies_per_target % 2:
        raise ValueError("each selectable target needs an even positive multiplicity")
    rows = []
    for i in range(copies_per_target//2):
        for toggle in (False, True):
            for sign in (1, -1):
                literals = [sign * (-v if toggle and j == 0 else v) for j,v in enumerate(ports)]
                rows.extend(star(next(pivots), literals))
    return rows


def maximum_port_neighborhood(private_frame):
    """A full closed balance check at a loaded port. All other boundary ports are balanced."""
    degree = 40 if private_frame else 80
    names = count(100)
    pivots = count(10000)
    rows = []
    for edge in range(degree):
        # In the one-sign chart pair parallel edges in opposite directions.
        neighbor = 2+(edge if private_frame else edge//2)
        ends = (1,neighbor) if edge % 2 == 0 else (neighbor,1)
        dummies = [next(names) for _ in range(59)]
        rows.extend(equality_stars(*ends, dummies, pivots, private_frame=private_frame))
    meter = (1, *(next(names) for _ in range(59)))
    rows.extend(balanced_bank(meter, 24, pivots))
    return rows


def signed_scopes(rows):
    slots = defaultdict(list)
    for p,a,b in rows:
        slots[abs(p)].extend((a,b))
    return {p:tuple(lits) for p,lits in slots.items()}
