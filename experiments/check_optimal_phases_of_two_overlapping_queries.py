"""Price fixed-magnitude purifications for two intersecting signed-row queries."""

from fractions import Fraction
from itertools import product

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from microscopic_output_from_signed_row_queries import anchor_flip, private_fields


def query_cover(mask):
    left, shared, right = (mask >> i & 1 for i in range(3))
    return left + right + shared*(1-left)*(1-right)


KERNEL = tuple(sum(query_cover(m) * (-1)**((m & x).bit_count()) for m in range(8))
               for x in range(8))


def integer_gauge(heights, sign_mask):
    v = [(-a if sign_mask >> i & 1 else a) for i, a in enumerate(heights)]
    return [[a*b*KERNEL[i ^ j] for j, b in enumerate(v)] for i, a in enumerate(v)]


def positive_grounded_cofactor(kernel):
    # Subtract the diagonal dual, ground word 111 and take fraction-free Schur pivots.
    a = [[kernel[i][j] - (sum(kernel[i]) if i == j else 0) for j in range(7)]
         for i in range(7)]
    divisor = 1
    while a:
        pivot = a[0][0]
        if pivot <= 0:
            return False
        new = []
        for i in range(1, len(a)):
            row = []
            for j in range(1, len(a)):
                q, r = divmod(pivot*a[i][j] - a[i][0]*a[0][j], divisor)
                assert r == 0
                row.append(q)
            new.append(row)
        a, divisor = new, pivot
    return True


def native_certificates():
    assert KERNEL == (9, -3, -1, -1, -3, 1, -1, -1)
    counts = [0, 0]
    for fields in product(range(5), repeat=3):
        heights = [1 << (128*sum(f for i,f in enumerate(fields) if x >> i & 1)) for x in range(8)]
        flip = 1 << 2 if all(fields) else 0
        k = integer_gauge(heights, flip)
        assert positive_grounded_cofactor(k)
        # The 111-anchored positive cofactor also proves uniqueness modulo a common vector.
        counts[bool(flip)] += 1
    return counts


def literal_fields(decorated):
    width = 10 + 3*int(decorated)
    representatives = {}
    for z in range(1 << width):
        representatives.setdefault(private_fields(z, decorated), z)
    assert len(representatives) == 27
    samples = 0
    for opposed in (False, True):
        # Outer raw sites 1 and 5 are fixed. Site 3 belongs to both rows.
        clauses = [(1,2,3), (-3 if opposed else 3,4,5)]
        anchor, _, rows = print_native(clauses, decorated)
        assert anchor == 6
        masks = literal_masks(rows[0] + rows[1])
        for (u, zu), (v, zv) in product(representatives.items(), repeat=2):
            slopes = (u[1], u[2] + (-1 if opposed else 1)*v[0], v[1])
            for invert in (0, 1):
                flip = anchor_flip(decorated) if invert else 0
                fixed = (invert << 5) | ((zu ^ flip) << 6) | ((zv ^ flip) << (6+width))
                base = loss(masks, fixed)
                for x in range(8):
                    assert base-loss(masks, fixed | (x << 1)) == sum(slopes[i] for i in range(3) if x >> i & 1)
                    samples += 1
    return samples


def intermediate_control():
    heights = [5**(3-x.bit_count()) * 36**x.bit_count() for x in range(8)]
    k = integer_gauge(heights, 0)
    real_optimum = sum(map(sum, k))
    for mask in range(0, 256, 2):
        assert sum(map(sum, integer_gauge(heights, mask))) >= real_optimum
    assert not positive_grounded_cofactor(k)
    phases = []
    for x in range(8):
        t = {2: Fraction(-1,16), 7: Fraction(1,1024)}.get(x, Fraction(0))
        phases.append(((1-t*t)/(1+t*t), 2*t/(1+t*t)))
    complex_energy = sum(k[i][j]*(phases[i][0]*phases[j][0] + phases[i][1]*phases[j][1])
                         for i in range(8) for j in range(8))
    gain = (real_optimum-complex_energy)/(8*sum(h*h for h in heights))
    assert gain == Fraction(113037198390, 621214956905481529)
    return gain


if __name__ == '__main__':
    print('unaltered and one-flip optimal phase certificates', native_certificates())
    print('actual bare and decorated energy comparisons', [literal_fields(d) for d in (False, True)])
    print('intermediate-ratio complex gain over the optimal real sign', intermediate_control())
