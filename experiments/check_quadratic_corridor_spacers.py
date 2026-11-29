"""Check the quadratic spacer contribution on the indexed, buffered grid order."""

from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod

from check_physical_xor_parent_law import native_term
from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, PrintedXorRing, chart_remainder
from interior_selector_marginal import W, private, trace_chain
from known_parent_xor_gas import BITS, COLORS, Group
from physical_xor_parent_law import open_factor
from relative_readouts_on_frustrated_grids import TiledGrid
from repeated_connectors_on_the_physical_grid import calibrated_bounds
from sat_bit_from_ordered_neutral_cycles import RepeatedCutOrder


def indexed_geometry():
    gain, maximum, _, _ = calibrated_bounds()
    assert maximum * gain == 64
    quartets = transitions = 0
    for repetition in (1, maximum):
        grid = TiledGrid(2, 6, (1, 0, 1), maximum, connector_repetition=repetition)
        ring = PrintedXorRing(grid.width, 200000, 190)
        order = RepeatedCutOrder(grid, ring)
        assert order.unaries == 0 and order.rounds == 1
        assert ring.repeats > CONTROLS and ring.equalities >= ring.work + 2
        limit = grid.width * CONTROLS * ring.repeats

        @cache
        def letter(position):
            raw = order.original(position % ring.total)
            return raw // (CONTROLS * ring.repeats) if raw < limit else None

        owners = {v: i for i, cell in enumerate(grid.cells) for v in cell}
        external = [0] * len(grid.cells)
        for index, (lo, hi) in enumerate(zip(grid.term_offsets, grid.term_offsets[1:])):
            a, b = grid.term_ports[index]
            v, w, sign = grid.cut.edges[index]
            if owners[v] != owners[w]:
                assert hi - lo == repetition
                external[owners[v]] += 2 * repetition
                external[owners[w]] += 2 * repetition
            for j, mate, cross in product({0, hi-lo-1}, BITS, {0, CONTROLS**2-1}):
                pos = 4 * ((2*(lo+j)+mate)*CONTROLS**2 + cross)
                expected = ((a+2*j)^mate, (b+2*j)^mate)
                assert (letter(pos), letter(pos+1)) == expected
                assert all(letter(p) is None for p in (pos+2, pos+3))
                assert grid.start[v] <= expected[0] < grid.start[v]+2*grid.sizes[v]
                assert grid.start[w] <= expected[1] < grid.start[w]+2*grid.sizes[w]
                assert (expected[0] ^ expected[1]) & 1 == sign
                quartets += 1
        assert max(external) <= 16*repetition

        def ordinary_start(site):
            return 2 * (order.cross_work + order.prefix(site))

        seam_count = [0] * len(grid.cells)
        for v in range(2, grid.cut.variables+1):
            site = grid.start[v]
            if owners[v] != owners[v-1]:
                seam_count[owners[v]] += 1
                seam_count[owners[v-1]] += 1
            # a > 504, so each physical site has an ordinary copy run.
            start = ordinary_start(site)
            assert [letter(start+d) for d in (-2, -1, 0, 1)] == [site-1, None, site, None]
            transitions += 1
        assert max(seam_count) <= 8
        first = ordinary_start(0)
        last = ordinary_start(grid.width)
        assert [letter(first+d) for d in (-2, -1, 0, 1)] == [None, None, 0, None]
        assert [letter(last+d) for d in (-2, -1, 0, 1)] == [grid.width-1, None, None, None]
        assert order.original(last) == limit
        assert ring.extra == grid.width + 1 + ring.selectors
        assert last + 2*ring.extra*ring.repeats == 2*ring.work
        assert [letter(d) for d in (-3, -2, -1)] == [None]*3
        assert order.original(ring.total-2) == ring.total-1   # native probe
        assert order.original(ring.total-1) >= ring.work      # last equality
        assert letter(0) is not None
        transitions += 3
        letter.cache_clear()
    return quartets, transitions


def compressed_seams():
    """Exhaust the geometrical overlap test on short grids, keeping both mate rails."""
    comparisons = spanning = 0
    for n, signs, h, b in ((6, (0, 1, 0), 1, 1), (4, (1, 1), 2, 2)):
        grid = TiledGrid(2, n, signs, h, connector_repetition=b)
        owners = {v: i for i, cell in enumerate(grid.cells) for v in cell}
        cell = [owners[bisect_right(grid.start[1:], e)] for e in range(grid.width)]
        exceptional = set()
        for e in range(grid.width-1):
            if cell[e] != cell[e+1]:
                exceptional.update((e, e+1))
        letters = []
        for e, f in grid.pairs:
            letters.extend((e, f, None, None))
            if cell[e] != cell[f]:
                exceptional.update((e, f))
        for e in range(grid.width):
            letters.extend((e, None, e, None))
        letters.extend((None, None, None))
        marks = [set(x for x in (e, letters[(i+1) % len(letters)]) if x is not None)
                 for i, e in enumerate(letters)]
        incident = defaultdict(set)
        for i, mark in enumerate(marks):
            for e in mark:
                incident[e].add(i)
        for i, mark in enumerate(marks):
            partners = {i, (i-1) % len(marks), (i+1) % len(marks)}
            for e in mark:
                for f in (e-1, e, e+1):
                    partners.update(incident[f])
            for j in partners:
                if j < i:
                    continue
                sites = mark | marks[j]
                cells = {cell[e] for e in sites}
                if len(cells) > 1:
                    assert {cell[e] for e in sites & exceptional} == cells
                    spanning += 1
                comparisons += 1
    assert spanning > 0
    return comparisons, spanning


@cache
def native_control_distribution(left, right, syndrome):
    """One gate control in the first of two copies at a parity-conditioned native edge."""
    words = tuple(product(BITS, repeat=5))
    group = Group("copy", (0,)*5, words, (left, right))
    weight = [[0, 0], [0, 0]]
    # Two identical isolated repetitions per native row. The active parent pins are true.
    penalty = F(2559, 2560)**2
    for word in words:
        controls = group.controls((1,), word)
        weight[word[0]][controls[5]] += penalty ** controls.count(0)
    masses = [sum(weight[y][c] * sum(weight[y ^ syndrome]) for y in BITS) for c in BITS]
    return sum(masses), tuple(z/sum(masses) for z in masses)


def joint_controls(other, s, t):
    """Physical path sites 0 and other, using the same gate if other=0."""
    table = [F(0)]*4
    names = sorted({0, 1, other, other+1})
    for assignment in product(BITS, repeat=len(names)):
        h = dict(zip(names, assignment))
        z, row = native_control_distribution(h[0], h[1], s)
        zz, col = native_control_distribution(h[other], h[other+1], t)
        assert z == native_control_distribution(0, 0, s)[0]
        assert zz == native_control_distribution(0, 0, t)[0]
        for a, b in product(BITS, repeat=2):
            probability = row[a]*col[b] if other else row[a]*int(a == b)
            table[2*a+b] += probability / 2**len(names)
    assert sum(table) == 1
    return table


@cache
def color_moment(c, d, marked):
    """Check each reduced left-color product against the native private-right transfer."""
    controls = (c, 1, d, 1)
    probs = []
    for control in controls:
        marginal = [sum(row) for row in private(control)]
        probs.append([F(p, sum(marginal)) for p in marginal])
    mean = F(0)
    for u in product(COLORS, repeat=4):
        weight = prod(p[z] for p, z in zip(probs, u))
        mean += weight*prod(open_factor(controls[e], u[e], u[(e+1) % 4], int(e == 3))
                            for e in marked)
    matrices = [native_term(x, False, int(i == 3), 1, "open" if i in marked else "closed")
                for i, x in enumerate(controls)]
    closed = [native_term(x, False, int(i == 3), 1, "closed") for i, x in enumerate(controls)]
    theta = F(3, W**2 - 1)
    assert F(trace_chain(matrices), trace_chain(closed)) == theta**len(marked)*mean
    return mean


def quadratic_coefficients():
    """Recover the full quadratic log coefficient, with open-parent and shared-letter cases."""
    checked = 0
    nonzero = set()
    for other in (0, 1, 3):
        for s, t in product(BITS, repeat=2):
            if not other and s != t:
                continue
            law = joint_controls(other, s, t)

            def moment(marked):
                return sum(p*color_moment(c, d, marked)
                           for p, (c, d) in zip(law, product(BITS, repeat=2)))

            single = [moment((e,)) for e in range(4)]
            z2 = cumulants = 0
            for i, j in combinations(range(4), 2):
                joint = moment((i, j))
                covariance = joint - single[i]*single[j]
                z2 += joint
                cumulants += covariance
                if (i, j) == (0, 2):
                    if other == 3:
                        assert covariance == 0
                    elif covariance:
                        nonzero.add(other)
                if (i, j) == (0, 3) and covariance:
                    nonzero.add("wrap")
                checked += 1
            # log Z = Z1*x + (Z2 - Z1^2/2)*x^2 + O(x^3).
            repeats = sum(m*m for m in single)/2
            assert z2 - sum(single)**2/2 == cumulants - repeats
    assert nonzero == {0, 1, "wrap"}
    return checked, color_moment.cache_info().currsize


def error_budget():
    a, j = 200000, 190
    theta, zeta, _ = chart_remainder(a, j, j)
    xi = F(1, 2**(96*(2*j//5-5)))
    g, h, u, _ = calibrated_bounds()
    assert g == GAIN*theta and 64*max(zeta, zeta+1204*(theta-xi)) < 1
    length = 56*h + 24
    d = length*(120*xi+1008*a*theta)
    root = F(1024, 7)
    # These absolute mixed costs are uniform in b. The spacer bound is a cost per b.
    one_selector = 480*length*xi
    inflated_zeta = zeta+1204*(theta-xi)
    inflated_d = length*(120+1008*a)*theta
    two_with_selector = 4*(xi/theta)*root*inflated_zeta*inflated_d
    at_least_three = 4*(64*zeta)*root*zeta*d
    two_spacers_per_b = 4*24*1008*a*(3+6*1008*a)*theta**2
    # K >= 40H already on a single cell. Use a small finite lower bound on N.
    assert 121*40*h > 6000
    both_phases = 8*F(3, 5)**6000
    fixed_per_b = one_selector + two_with_selector + at_least_three + two_spacers_per_b + both_phases
    assert fixed_per_b < g*F(1, 2**1700)
    # Marginalizing later pairs contributes at most u^2 by the tilt covariance bound.
    gamma2_floor = 1-F(1, 2**209)
    assert (fixed_per_b+u*u) < g*gamma2_floor*F(1, 2**1600)
    return fixed_per_b/g, (fixed_per_b+u*u)/(g*gamma2_floor)


def hidden_tilt_odds():
    """An additive fixed-exterior residual whose marginal mixed error has order u²."""
    checked = 0
    for bits in range(1, 65):
        h = 1 + F(1, 2**bits)
        tilt = (h*h-1)/(h*h+1)
        for direction in (-1, 1):
            tables = [[h**(z*(i+direction*j)) for i, j in product(BITS, repeat=2)]
                      for z in (-1, 1)]
            for a, b, c, d in tables:
                assert a*d == b*c
            a, b, c, d = map(sum, zip(*tables))
            assert a*d/(b*c) == 1 + direction*tilt**2
            checked += 1
    return checked


if __name__ == "__main__":
    quartets, transitions = indexed_geometry()
    pairs, spanning = compressed_seams()
    covariances, native = quadratic_coefficients()
    error_budget()
    print(f"Registered order: {quartets} crossed quartets, {transitions} transition checks.")
    print(f"Compressed overlap inventory: {pairs} mark pairs, {spanning} spanning cells.")
    print(f"Miniature path: {covariances} covariances, {native} literal color transfers.")
    print("Hidden-tilt odds with zero fixed-exterior interaction:", hidden_tilt_odds())
    print("Exact mixed error per bg < 2^-1700; marginalized error per B < 2^-1600.")
