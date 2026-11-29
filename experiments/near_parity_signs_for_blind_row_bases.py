"""Matching parity exceptions and signed ORs on regular three-partite cells."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from random import SystemRandom

from odd_bases_on_signed_source_clauses import greedy_basis, odd_equation
from uniform_xor_packet_failures import regular_scopes


def stacked_regular_scopes(side, layers, rng):
    if side < 1 or layers < 1:
        raise ValueError("positive side size and layer count required")
    return tuple(row for _ in range(layers) for row in regular_scopes(side, rng))


def row_neighbors(scopes):
    stars = defaultdict(set)
    for i, row in enumerate(scopes):
        for v in row:
            stars[abs(v)].add(i)
    return tuple(frozenset().union(*(stars[abs(v)] for v in row)) - {i}
                 for i, row in enumerate(scopes))


def isolated_marks(neighbors, active):
    active = frozenset(active)
    return frozenset(i for i in active if neighbors[i].isdisjoint(active))


def sign_from_matching(scopes, marked, rng):
    """Forbid a random odd corner off the matching and a nonzero even corner on it."""
    rows = []
    for i, row in enumerate(scopes):
        choices = (3,5,6) if i in marked else (1,2,4,7)
        corner = rng.choice(choices)
        rows.append(tuple(-v if corner >> j & 1 else v for j, v in enumerate(row)))
    return tuple(rows)


def draw_near_parity_rows(scopes, activity, rng=None):
    activity = Fraction(activity)
    if not 0 < activity < 1:
        raise ValueError("expected activation probability strictly between zero and one")
    rng = SystemRandom() if rng is None else rng
    active = [i for i in range(len(scopes)) if rng.randrange(activity.denominator) < activity.numerator]
    marked = isolated_marks(row_neighbors(scopes), active)
    return sign_from_matching(scopes, marked, rng), marked


def zero_compatible_basis(rows):
    """Return an odd row basis containing the perfect zero word when these rows span."""
    basis = greedy_basis(rows, [j for j, row in enumerate(rows) if odd_equation(row)[1] == 0])
    if len(basis) != len(greedy_basis(rows, range(len(rows)))):
        raise ValueError("zero-compatible rows do not span the row space")
    return basis


def basis_coordinates(scopes, basis):
    """Return the unique mask of basis rows representing each incidence row."""
    row_masks = [odd_equation(row)[0] for row in scopes]
    pivots = {}

    def reduce(mask, coordinates):
        while mask and mask.bit_length() in pivots:
            vector, change = pivots[mask.bit_length()]
            mask ^= vector
            coordinates ^= change
        return mask, coordinates

    for j, i in enumerate(basis):
        mask, coordinates = reduce(row_masks[i], 1 << j)
        if not mask:
            raise ValueError("the supplied basis is dependent")
        pivots[mask.bit_length()] = mask, coordinates
    result = []
    for row in row_masks:
        mask, coordinates = reduce(row, 0)
        if mask:
            raise ValueError("the supplied basis does not span all rows")
        result.append(coordinates)
    return tuple(result)


def cyclic_latin_scopes(side):
    return tuple((1+i, 1+side+j, 1+2*side+(i+j)%side)
                 for i, j in product(range(side), repeat=2))


def latin_near_parity_fixture():
    """The 361 false corners and one predeclared full unsigned basis, in printed order."""
    corners = (
        "2141777721717717421" "4111172712772422741" "7124147244771727724"
        "6417127471714722212" "2744741722717427747" "4147122214111171424"
        "1244122424474771147" "4724142712172127727" "2174714221411442742"
        "1127217241272717471" "4741224247241747211" "1222244444414272141"
        "7172241712144417411" "4111711227217222177" "4474124111447747114"
        "7142744224224141714" "2741424424112212714" "1111447721412222441"
        "4222142247212417747"
    )
    basis = (122,92,84,107,204,81,285,208,60,269,289,169,178,233,335,16,65,191,
             222,34,83,223,197,328,216,212,3,355,217,327,93,303,325,72,247,281,
             226,198,118,88,175,57,302,40,11,22,357,170,190,133,279,315,6,276,275)
    rows = tuple(tuple(-v if int(c) >> j & 1 else v for j, v in enumerate(row))
                 for c, row in zip(corners, cyclic_latin_scopes(19), strict=True))
    return rows, basis
