"""Read a clean basis and the possible defect rows on a promised switched source."""

from affine_product_side_search import solve_rows
from near_parity_signs_for_blind_row_bases import row_neighbors
from odd_bases_on_signed_source_clauses import greedy_basis, odd_equation


def separated_packing(scopes, distance=40):
    """Greedy packing in the row-intersection graph, breaking ties by input order."""
    if distance < 1:
        raise ValueError("distance must be positive")
    adjacency = row_neighbors(scopes)
    blocked = set()
    packing = []
    for row in range(len(scopes)):
        if row in blocked:
            continue
        packing.append(row)
        visited = {row}
        frontier = {row}
        for _ in range(distance-1):
            following = {j for i in frontier for j in adjacency[i]} - visited
            if not following:
                break
            visited.update(following)
            frontier = following
        blocked.update(visited)
    return tuple(packing)


def decode_packing(scopes, read_corner, packing=None):
    """Return best word, its loss, and the error support on the stated promise.

    Row i's query returns its forbidden corner as an integer in [0,7].
    Scope entries are positive, one-based raw variable names in literal order.
    A supplied packing may replace the canonical packing if its complement
    spans the same codimension-two row space and it contains all parity errors.
    """
    sites = max(v for row in scopes for v in row)
    packing = tuple(separated_packing(scopes) if packing is None else packing)
    reserved = set(packing)
    if reserved - set(range(len(scopes))) or len(reserved) != len(packing):
        raise ValueError("invalid row set")
    basis = greedy_basis(scopes, (i for i in range(len(scopes)) if i not in reserved))
    if len(basis) != sites-2 or len(basis) != len(greedy_basis(scopes, range(len(scopes)))):
        raise ValueError("the exterior must span the original codimension-two row space")

    def read(i):
        corner = read_corner(i)
        if not isinstance(corner, int) or not 0 <= corner < 8:
            raise ValueError("expected a three-bit forbidden corner")
        return corner

    equations = [(odd_equation(scopes[i])[0], 1 ^ (read(i).bit_count() % 2)) for i in basis]
    origin, directions = solve_rows(equations, sites)
    words = [origin]
    for vector in filter(None, directions):
        words.extend([x ^ vector for x in words])

    def restriction(x, row):
        return sum(((x >> (v-1)) & 1) << j for j, v in enumerate(row))

    corners = {i: read(i) for i in packing}
    errors = frozenset(i for i, f in corners.items()
                       if (restriction(origin, scopes[i]).bit_count()-f.bit_count()) % 2 == 0)
    best_loss, best = min((sum(restriction(x, scopes[i]) == f for i, f in corners.items()), x)
                          for x in words)
    return best, best_loss, errors
