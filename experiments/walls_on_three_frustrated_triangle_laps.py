"""Planted parity classes, literal cold walls, and the private one-site conductance cut."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod

from passive_packet_perfect_sample import weighted_index
from planar_face_spin_weights import binary_log_floor
from separated_frustrated_triangle_records import PATTERNS


def class_laps(n, rng):
    if n < 4 or n % 4:
        raise ValueError("use four equally sized parity classes")
    order = []
    for lane in range(3):
        sides = [[v for v in range(n) if PATTERNS[v % 4][lane] == parity] for parity in (0, 1)]
        for group in sides:
            rng.shuffle(group)
        order.extend(3*v+lane for pair in zip(*sides) for v in pair)
    return tuple(order)


def host_edges(order):
    vertices = [m//3 for m in order]
    return Counter(tuple(sorted((a, vertices[i-1]))) for i, a in enumerate(vertices))


def distinct_nearby(order):
    return all(m//3 != order[i-d]//3 for i, m in enumerate(order) for d in (1, 2))


def simplify_laps(order):
    """Exchange same-parity positions inside one lap until every graph edge is simple."""
    n = len(order)//3
    order = list(order)
    if not distinct_nearby(order):
        raise ValueError("start with distinct names at distances one and two")
    swaps = 0
    while True:
        edges = host_edges(order)
        if max(edges.values()) == 1:
            return tuple(order), swaps
        i = next(i for i, m in enumerate(order) if edges[tuple(sorted((m//3, order[i-1]//3)))] > 1)
        lane = n*(i//n)
        for j in range(lane + i % 2, lane+n, 2):
            if min(abs(j-i), len(order)-abs(j-i)) <= 4:
                continue
            order[i], order[j] = order[j], order[i]
            if distinct_nearby(order) and len(host_edges(order)) > len(edges):
                swaps += 1
                break
            order[i], order[j] = order[j], order[i]
        else:
            raise ValueError("the finite lap has no improving permitted exchange")


def positions_by_triangle(order):
    positions = [[] for _ in range(len(order)//3)]
    for i, mark in enumerate(order):
        positions[mark//3].append(i)
    return tuple(tuple(p) for p in positions)


def packed_records(order):
    options = [tuple(sum(b << i for b, i in zip(pattern, p)) for pattern in PATTERNS)
               for p in positions_by_triangle(order)]
    words = [0]
    for states in options:
        words = [u | v for u in words for v in states]
    return words


def walls(word, length):
    rotated = ((word << 1) & ((1 << length)-1)) | (word >> (length-1))
    return (word ^ rotated).bit_count()


def planted_word(order, values):
    n = len(order)//3
    z = sum(values[i//n] << i for i in range(len(order)))
    b = z ^ sum(1 << i for i in range(1, len(order), 2))
    return b, z


def joint_loss(b, h, length):
    """Raw optimum over native helpers at this fixed legal geometry and private state."""
    next_state = (h >> 1) | ((h & 1) << (length-1))
    # The all-A endpoint mismatches sum to length. The marked one also
    # charges its two state mismatches, and saves one frustrated core row.
    return 2*length + (b & h).bit_count() - (b & next_state).bit_count()


def private_weight(order, penalty_bits=256, *, closed_laps=False, helper_weights=(1, 1)):
    """Compile an absolute private atom evaluator without enumerating other state words."""
    t_inverse = 1 << penalty_bits
    length = len(order)
    n = length//3
    zero, one = helper_weights
    if min(zero, one) < 0 or zero+one <= 0:
        raise ValueError("the native helper field needs positive total nonnegative mass")
    following = [(i+1) % length for i in range(length)]
    if closed_laps:
        for lane in range(3):
            following[(lane+1)*n-1] = lane*n
    triangle = positions_by_triangle(order)
    local = {(i, j, k): t_inverse**2 + sum(t_inverse**(4-u-v) for u, v in combinations((i, j, k), 2))
             for i in range(3) for j in range(3) for k in range(3)}
    def score(h):
        bits = [(h >> i) & 1 for i in range(length)]
        errors = [a+1-bits[following[i]] for i, a in enumerate(bits)]
        bad = sum(not (a or bits[following[i]]) for i, a in enumerate(bits))
        helper = (zero+t_inverse*one)**bad * ((zero+one)*t_inverse)**(length-bad)
        return helper * prod(local[tuple(errors[i] for i in p)] for p in triangle)
    # Restore the common 2^(3n+1) lifts, the base t^(3n), a t per triangle,
    # and the t^3n and t^4n denominators used for integral helper/triangle tables.
    return score, F(1 << (3*n+1), t_inverse**(11*n))


def private_scores(order, penalty_bits=256):
    score, scale = private_weight(order, penalty_bits)
    return [score(h) for h in range(1 << len(order))], scale


def planted_weight_ratios(order, t=F(1, 1 << 256)):
    """Relative full private-atom weights from the owners of the two changed joins."""
    n = len(order)//3
    a = (1+t)**2/(1+3*t*t)
    weights = []
    for phase in PATTERNS:
        seams = [order[(j+1)*n-1]//3 for j in range(3) if phase[j] != phase[(j+1) % 3]]
        if not seams:
            weights.append(F(1))
        elif seams[0] == seams[1]:
            weights.append(t*a)
        else:
            weights.append((1+t)*t*a*a/2)
    return weights


def planted_heat_bath(order, current, rng):
    """An invariant collapsed update on the four named alternating-lap words."""
    mask = (1 << len(order))-1
    modes = [mask ^ planted_word(order, values)[0] for values in PATTERNS]
    if current not in modes:
        return current
    return modes[weighted_index(planted_weight_ratios(order), rng)]


def cut_conductance(order, scores):
    """Enclose the true Gibbs flow by rounding each scaled rational transition downward."""
    n = len(order)//3
    mask = (1 << n)-1
    checker = sum(1 << i for i in range(1, n, 2))
    shore = [((~h ^ checker) & mask).bit_count() < n//2 for h in range(len(scores))]
    basin = min(sum(w for w, inside in zip(scores, shore) if inside),
                sum(w for w, inside in zip(scores, shore) if not inside))
    flow = terms = 0
    for h, on_left in enumerate(shore):
        if on_left:
            for i in range(n):
                neighbor = h ^ (1 << i)
                if not shore[neighbor]:
                    a, b = scores[h], scores[neighbor]
                    flow += (a*b << 32)//(a+b)
                    terms += 1
    denominator = (1 << 32)*len(order)*basin
    return binary_log_floor(F(flow, denominator)), binary_log_floor(F(flow+terms, denominator)), terms
