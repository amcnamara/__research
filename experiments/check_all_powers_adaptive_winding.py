"""Check the seven native clauses separating adaptive and fixed internal pins."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from check_paired_winding_at_native_junctions import integer_h, ratio_floor
from check_sat_loss_at_five_row_junctions import print_native
from paired_winding_at_native_junctions import windable
from three_junction_winding_on_five_external_bits import JoinedPath, ThreeJunctionSource
from windable_table_exchange import fewest_interior_pins


SCOPES = ((1, 2, 3), (3, 4, 5), (5, 6, 7))
CORNERS = ((1, 3, 5), (0,), (4, 5, 6))
POWERS = (1, 2, 3, 8, 9, 17, 25, 33)


def literal_row(scope, corner):
    return tuple(-site if (corner >> (2-i)) & 1 else site
                 for i, site in enumerate(scope))


def local_tables(entries):
    return tuple(tuple(prod(entries[(word ^ corner).bit_count()] for corner in group)
                       for word in range(8)) for group in CORNERS)


def ternary_products(values):
    return tuple(values[i] * values[i ^ 7] for i in range(4))


def certificate(entries, setting):
    h0, h1, h2, h3 = entries
    left, middle, right = local_tables(entries)
    upper = (h1*h2**2, h1*h2*h3, h1*h2*h3, h3*h2**2)
    lower = (h0*h1**2, h0*h1*h2, h0*h1*h2, h2*h1**2)
    assert right == upper + lower
    U, V, _, W = upper
    u, v, _, w = lower
    if setting is None:
        # Keep the scalar U in the direct table so every check stays integral.
        center = tuple(U*h + u*j for h, j in zip(entries, entries[1:]))
        direct = tuple(sum(left[x] * middle[4*x+2*(i >> 2)+y] * right[4*y+(i & 3)]
                           for x, y in product((0, 1), repeat=2)) for i in range(8))
        assert all(U*h <= m <= 2*U*h for m, h in zip(center, entries))
    else:
        center = entries[setting:setting+3]
        direct = tuple(sum(middle[4*setting+2*(i >> 2)+y] * right[4*y+(i & 3)]
                           for y in (0, 1)) for i in range(8))
    m0, m1, m2 = center
    p0, p1, p2, p3 = ternary_products(direct)
    assert p1 == p2 == (m0*V + m1*v)*(m1*V + m2*v)
    assert p0-p3 == (m0*m2-m1**2)*(U*w-W*u)
    assert windable(direct) == (setting == 1)

    difference = abs(p0-p3)
    if setting == 1:
        assert difference*h3**2 <= p1*abs(h1*h3-h2**2) <= p1*h3**2
    else:
        assert u*W*2 <= U*w and 8*h0*h2 <= h1**2
        assert difference*64*h0*h3**2 >= p1*h1**2*h2
        assert h1**2*h2 > 128*h0*h3**2
    return p0, p1, p2, p3


def four_native_inputs():
    base = [literal_row(scope, corner) for scope, group in zip(SCOPES, CORNERS)
            for corner in group]
    records = []
    for yes in (False, True):
        rows = (base*9 if yes else
                base + [literal_row(scope, mask) for scope, group in zip(SCOPES, CORNERS)
                        for _ in group for mask in range(8)])
        assert Counter(tuple(sorted(map(abs, row))) for row in rows) == dict(zip(SCOPES, (27, 9, 27)))
        losses = [sum(all(((word >> (abs(lit)-1)) & 1) == (lit < 0) for lit in row)
                      for row in rows) for word in range(128)]
        assert min(losses) == (0 if yes else 7) and losses.count(min(losses)) == 34
        for decorated in (False, True):
            source = ThreeJunctionSource(rows, decorated)
            path = JoinedPath((3, 5), source.incidences, source.signatures, {},
                              require_windable=False)
            assert not path.windable() and fewest_interior_pins(path, {})[0] == (3, 5)
            full = tuple(int(weight) for weight in path.table.values())
            products = tuple(full[i]*full[i ^ 7] for i in range(4))
            deficit = 2*max(products)-sum(products)
            assert deficit > 0
            floor = ratio_floor(deficit, sum(full)**2)
            for site, val in product((3, 5), (0, 1)):
                pinned = JoinedPath((3, 5), source.incidences, source.signatures, {site: val},
                                    require_windable=False)
                near = slice(0, 2) if site == 3 else slice(3, 5)
                far = tuple(int(weight) for bits, weight in pinned.table.items()
                            if bits[near] == (0, 0))
                assert windable(far) == bool(val)
            for bits in product((0, 1), repeat=2):
                pinned = JoinedPath((3, 5), source.incidences, source.signatures,
                                    dict(zip((3, 5), bits)), require_windable=False)
                assert all(sum(term != 0 for term in row) == 1 for row in pinned.terms)
            _, _, blocks = print_native(rows, decorated)
            printed = sum(map(len, blocks))
            assert printed == (1575 if decorated else 1197)
            records.append((yes, decorated, printed, min(losses), floor))
    assert [r[-1] for r in records] == [-16, -17, -104, -115]
    return records


def main():
    checks = 0
    for decorated in (False, True):
        native = integer_h(decorated)
        ratios = [Fraction(h, native[1]) for h in native]
        assert 0 < ratios[0] < Fraction(1, 1 << 240)
        assert 2 < ratios[2] < 3 and 5 < ratios[3] < 8
        for power in POWERS:
            entries = tuple(h**power for h in native)
            for setting in (0, 1, None):
                certificate(entries, setting)
                checks += 1
    print(f"{checks} direct all-power certificate tests across {len(POWERS)} powers")
    for yes, decorated, rows, minimum, floor in four_native_inputs():
        print("YES" if yes else "NO", "decorated" if decorated else "bare",
              f"{rows} native rows, minimum {minimum}, log2 strict deficit floor {floor}")


if __name__ == "__main__":
    main()
