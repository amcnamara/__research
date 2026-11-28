"""Greedy ordinary-clause parity bases and connected tripartite source controls."""

from itertools import combinations
from math import comb

from affine_product_side_search import solve_rows
from girth_in_the_truth_heat_bath_barrier import ball


def odd_equation(row):
    mask = sum(1 << (abs(literal) - 1) for literal in row)
    return mask, 1 ^ (sum(literal < 0 for literal in row) % 2)


def greedy_basis(rows, order):
    """Return original row indices, including the original signed right sides."""
    pivots = {}
    retained = []
    for index in order:
        mask, _ = odd_equation(rows[index])
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = mask
                retained.append(index)
                break
            mask ^= pivots[pivot]
    return tuple(retained)


def basis_fiber(rows, retained):
    names = max(abs(lit) for row in rows for lit in row)
    origin, directions = solve_rows((odd_equation(rows[i]) for i in retained), names)
    return origin, tuple(d for d in directions if d)


def signed_row(scope, rhs, choice=0):
    """Both constant words pass. The parity of the unique false corner is 1-rhs."""
    corners = (1, 2, 4) if rhs == 0 else (3, 5, 6)
    corner = corners[choice % 3]
    return tuple(-v if corner >> i & 1 else v for i, v in enumerate(scope))


def join_cells(cells, port=1):
    """Give consecutive cells one shared bridge clause with its own private pivot."""
    rows, ports = [], []
    count = 0
    for cell in cells:
        if not any(abs(v) == port for row in cell for v in row):
            raise ValueError("the bridge port must occur in each cell")
        ports.append(count + port)
        rows.extend(tuple((abs(v) + count) * (1 if v > 0 else -1) for v in row)
                    for row in cell)
        count += max(abs(v) for row in cell for v in row)
    for left, right in zip(ports, ports[1:]):
        count += 1
        rows.append((-left, right, count))
    return rows


def separated_triples(part_size, degree, girth):
    """Grow a bounded-degree three-partite cell at the requested incidence girth."""
    sites = 3 * part_size
    graph = [set() for _ in range(sites)]
    available = [set(range(i * part_size, (i + 1) * part_size)) for i in range(3)]
    degrees = [0] * sites
    radius = max(1, girth // 2 - 1)
    rows = []
    while all(available):
        a = min(available[0])
        first = ball(graph, a, radius)
        possible_b = available[1] - first
        if not possible_b:
            break
        b = min(possible_b)
        possible_c = available[2] - first - ball(graph, b, radius)
        if not possible_c:
            break
        c = min(possible_c)
        sites_for_row = (a, b, c)
        rows.append(tuple(v + 1 for v in sites_for_row))
        for u, v in combinations(sites_for_row, 2):
            graph[u].add(v)
            graph[v].add(u)
        for i, v in enumerate(sites_for_row):
            degrees[v] += 1
            if degrees[v] == degree:
                available[i].remove(v)
    return rows


def far_right_sides(scopes, minimum):
    """Minimize the conditional count of words at distance strictly below minimum.

    Enumeration costs exponential time in the cell size, which is fixed at fixed girth.
    The returned integer packs the chosen bits in the input clause order.
    """
    n = max(v for row in scopes for v in row)
    masks = [sum(1 << (v - 1) for v in row) for row in scopes]
    code = {sum(((x & mask).bit_count() % 2) << i for i, mask in enumerate(masks))
            for x in range(1 << n)}
    prefix = 0
    for i in range(len(scopes)):
        remaining = len(scopes) - i - 1
        counts = [0]
        for j in range(remaining + 1):
            counts.append(counts[-1] + comb(remaining, j))
        def close_count(bit):
            candidate = prefix | (bit << i)
            mask = (1 << (i + 1)) - 1
            total = 0
            for c in code:
                needed = minimum - ((candidate ^ c) & mask).bit_count()
                total += counts[max(0, min(needed, remaining + 1))]
            return total
        if close_count(1) < close_count(0):
            prefix |= 1 << i
    return prefix, min((prefix ^ c).bit_count() for c in code)


def twisted_cell_row(h, a, b):
    """One signed clause of the Latin square on two h-bit coordinates."""
    size = 1 << (2 * h)
    rhs = ((a >> h) & b).bit_count() % 2
    scope = (1 + a, 1 + size + b, 1 + 2 * size + (a ^ b))
    return signed_row(scope, rhs, a + 2 * b)
