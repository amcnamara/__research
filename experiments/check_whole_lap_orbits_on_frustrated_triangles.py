"""Enumerate the complete native orbit flow and verify the layout symmetry at fixed weights."""

from fractions import Fraction as F
from itertools import product
from random import Random

from budgeted_cuts_on_euler_clause_orders import triangle_law
from check_walls_on_three_frustrated_triangle_laps import layout
from counted_boundaries_on_a_private_clause_cycle import BITS, IDENTITY, matrix_product
from walls_on_three_frustrated_triangle_laps import PATTERNS, packed_records, private_weight
from whole_lap_orbits_on_frustrated_triangles import LapOrbitLaw


def literal_partition(law, order, t, fields):
    """Sum the original helper truth tables at each legal geometry, then trace the private cycle."""
    n = len(order)//3
    matrices = []
    for transfer in law.transfers:
        matrices.append([tuple(sum(weight*t**loss for weight, loss in
                                   zip(fields, transfer.costs[0, b, left, right]))
                               for left, right in product(BITS, repeat=2)) for b in BITS])
    total = F(0)
    for b in packed_records(order):
        matrix = IDENTITY
        for i, pair in enumerate(matrices):
            matrix = matrix_product(matrix, pair[(b >> i) & 1])
        total += t**(3*n-b.bit_count())*(matrix[0]+matrix[3])
    return (1 << (3*n+1))*total


def rotate_layout(order, phase):
    n = len(order)//3
    result = []
    for j in range(3):
        for k in range(n):
            old = order[n*j+(k+phase[j]) % n]//3
            moved = tuple(x ^ y for x, y in zip(PATTERNS[old % 4], phase))
            result.append(3*(4*(old//4)+PATTERNS.index(moved))+j)
    return tuple(result)


def rotate_private(h, n, phase):
    return sum(((h >> (n*j+(k+phase[j]) % n)) & 1) << (n*j+k) for j in range(3) for k in range(n))


def full_orbits():
    rng = Random(16513)
    order = layout(4, 73)
    length = len(order)
    law = triangle_law(order, [(0, 1)]*length, frustrated=range(4))
    results = []
    comparisons = 0
    for fields in ((1, 1), (0, 1)):
        for penalty in (2, 8, 256):
            model = LapOrbitLaw(order, penalty, helper_weights=fields)
            raw, scale = private_weight(order, penalty, helper_weights=fields)
            closed, _ = private_weight(order, penalty, closed_laps=True, helper_weights=fields)
            full = [raw(h) for h in range(1 << length)]
            base = [closed(h) for h in range(1 << length)]
            assert sum(full)*scale == literal_partition(law, order, model.t, fields)
            if penalty == 256:
                for h in range(1 << length):
                    assert F(full[h], base[h]) == model.seam_factor(h)
                    if min(h ^ mask for mask in model.masks) != h:
                        continue
                    relative = model.weights(h)
                    for j, mask in enumerate(model.masks):
                        assert F(full[h ^ mask], full[h]) == relative[j]/relative[0]
                        assert F(base[h ^ mask], base[h]) == model.closed_ratios(h)[j]
                        comparisons += 1
                for _ in range(4):
                    h = rng.randrange(1 << length)
                    assert h ^ model.draw(h, rng) in model.masks
            true, number, denoms = model.exact_flow()
            auxiliary, closed_number, _ = model.exact_flow(closed_laps=True)
            assert number == closed_number == 1024 and 0 < true < 1
            if fields[0] == 0:
                assert auxiliary == F(1, 2) and true >= 1/(1+model.t**-12)
            results.append((fields, penalty, int(true*10**8), int(auxiliary*10**8), denoms))
    return comparisons, results


def rotation_and_conditionals():
    rng = Random(12645)
    comparisons = conditionals = 0
    for n in (4, 12, 32):
        order = layout(n, n+19)
        phase = (1, 1, 0)
        permutation = rotate_layout(order, phase)
        assert all(PATTERNS[(mark//3) % 4][i//n] == i % 2 for i, mark in enumerate(permutation))
        model = LapOrbitLaw(order, 8)
        closed, _ = private_weight(order, 8, closed_laps=True)
        rotated, _ = private_weight(permutation, 8, closed_laps=True)
        mask = model.masks[PATTERNS.index(phase)]
        count = range(1 << (3*n)) if n == 4 else [rng.randrange(1 << (3*n)) for _ in range(24)]
        for h in count:
            moved = rotate_private(h, n, phase)
            assert closed(h) == rotated(moved)
            before = ((~h ^ model.checker) & model.lanes[0]).bit_count()
            after = ((~moved ^ model.checker) & model.lanes[0]).bit_count()
            assert before+after == n
            comparisons += 1
        for i in range(2*n):
            h = rng.randrange(1 << (3*n)) & ~(1 << i)
            h1 = h | (1 << i)
            odd = F(closed(h1), closed(h))
            transformed = F(closed(h1 ^ mask), closed(h ^ mask))
            assert transformed == odd*model.corner**2
            p, q = odd/(1+odd), transformed/(1+transformed)
            assert p-q >= (1-model.corner**2)*p*(1-p)
            conditionals += 1
    return comparisons, conditionals


def partial_pins():
    rng = Random(591)
    order = layout(4, 73)
    model = LapOrbitLaw(order, 3)
    pinned, _ = private_weight(order, 3, closed_laps=True, helper_weights=(0, 1))
    checked = 0
    def following(i):
        return 4*(i//4)+(i+1) % 4

    for count in range(13):
        free = rng.sample(range(12), count)
        def score(h):
            return pinned(h)*2**count * model.corner ** sum(
                not ((h >> i & 1) or (h >> following(i) & 1)) for i in free)
        for _ in range(12):
            h = rng.randrange(1 << 12)
            for mask in model.masks:
                active = [i for i in free if mask >> i & 1]
                exponent = sum((h >> i & 1)+(h >> following(i) & 1)-1 for i in active)
                ratio = F(score(h ^ mask), score(h))
                assert ratio == model.corner**exponent and ratio >= model.corner**len(active)
                checked += 1
    return checked


if __name__ == "__main__":
    print("Closed/printed orbit weights, helper field, penalty, actual/reference flow times 10^8 and denominators",
          full_orbits())
    print("Exact phase-rotation masses and conditional odds tilts", rotation_and_conditionals())
    print("Whole-lap weight ratios under partial original helper pins", partial_pins())
