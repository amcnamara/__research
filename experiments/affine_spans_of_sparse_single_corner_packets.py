"""Exhibit a kernel basis as differences of literal satisfying words inside a supplied flat."""

from collections import deque

from conditional_implication_moments import solve_gf2
from entropy_of_quadratic_encoders_on_energy_shells import binary_rank


def sites(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def square_neighborhoods(rows, q):
    adjacent = [0]*q
    for row in rows:
        ids = [abs(v)-1 for v in row]
        if len(ids) != 3 or len(set(ids)) != 3 or min(ids) < 0 or max(ids) >= q:
            raise ValueError("proper signed ternary rows inside the source required")
        scope = sum(1 << j for j in ids)
        for j in ids:
            adjacent[j] |= scope ^ (1 << j)
    result = []
    for j, near in enumerate(adjacent):
        ball = near | (1 << j)
        for i in sites(near):
            ball |= adjacent[i]
        result.append(ball)
    return result


def separated_pivots(matrix, balls):
    """Greedily select independent columns with disjoint radius-one neighborhoods."""
    basis = {}
    selected = blocked = 0
    for i, closed_ball in enumerate(balls):
        if blocked >> i & 1:
            continue
        col = sum(((row >> i) & 1) << j for j, row in enumerate(matrix))
        while col:
            pivot = col.bit_length()-1
            if pivot not in basis:
                basis[pivot] = col
                selected |= 1 << i
                blocked |= closed_ball
                break
            col ^= basis[pivot]
        if len(basis) == len(matrix):
            return selected
    return 0 if not matrix else None


def matching_word(rows, q, reserved):
    """Fix one distinct satisfying literal per clause outside the reserved coordinates."""
    owner = [-1]*q
    selected = [-1]*len(rows)
    for root in range(len(rows)):
        pending = deque([root])
        previous = {}
        while pending:
            u = pending.popleft()
            for lit in rows[u]:
                v = abs(lit)-1
                if reserved >> v & 1 or v in previous:
                    continue
                previous[v] = u
                if owner[v] < 0:
                    break
                pending.append(owner[v])
            else:
                continue
            while v >= 0:
                u = previous[v]
                owner[v], selected[u], v = u, v, selected[u]
            break
        else:
            raise ValueError("no clause-saturating matching outside the reserved sites")
    word = 0
    for row, chosen in zip(rows, selected):
        if chosen+1 in row:
            word |= 1 << chosen
    return word, selected


def affine_witnesses(rows, q, equations, pivots):
    """Return a satisfying point and q-r satisfying pairs with independent differences."""
    if pivots.bit_count() != len(equations) or pivots >> q:
        raise ValueError("expected one distinct pivot per independent equation")
    def fill(word):
        values = solve_gf2((row & pivots, value ^ ((row & word).bit_count() & 1))
                           for row, value in equations)
        if values is None:
            raise ValueError("invalid column basis or inconsistent right-hand sides")
        return word | values
    if binary_rank(row & pivots for row, _ in equations) != len(equations):
        raise ValueError("the supplied columns do not span the constraints")
    first, _ = matching_word(rows, q, pivots)
    pairs = []
    for i in sites(((1 << q)-1) ^ pivots):
        free = 1 << i
        x, choices = matching_word(rows, q, pivots | free)
        pairs.append((fill(x), fill(x | free), choices))
    return fill(first), pairs
