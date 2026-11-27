"""Exact true-product tangent, clause-range synthesis, and spectator controls."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


# Rational points on the unit circle, with tilt t=s/c in (0,1).
ANGLES = [(Q(4, 5), Q(3, 5)), (Q(12, 13), Q(5, 13)), (Q(21, 29), Q(20, 29))]


def spin(word, i):
    return -1 if word & (1 << i) else 1


def tensor(local):
    return tuple(prod(v[(x >> i) & 1] for i, v in enumerate(local))
                 for x in range(1 << len(local)))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def scaled(scalar, x):
    return tuple(scalar*a for a in x)


def logical_word(n, word, c, s):
    return tensor([(c, spin(word, i)*s) for i in range(n)])


def tangent(n, word, i, c, s):
    factors = [(c, spin(word, j)*s) for j in range(n)]
    factors[i] = (-s, spin(word, i)*c)
    return tensor(factors)


def detecting_word(n, word, c, s):
    return tensor([(s, spin(word, i)*c) for i in range(n)])


def project_clause(vec, scope, row, c, s):
    """Full physical row mask, with only its bits in scope used."""
    positions = [i for i in range((len(vec)-1).bit_length()) if scope & (1 << i)]
    width = len(positions)
    embedded = [sum(((a >> j) & 1) << i for j, i in enumerate(positions)) for a in range(1 << width)]
    v = tensor([(s, spin(row, i)*c) for i in positions])
    output = [Q(0)] * len(vec)
    for base in range(len(vec)):
        if base & scope:
            continue
        coefficient = sum(vec[base | a]*v[j] for j, a in enumerate(embedded))
        for j, a in enumerate(embedded):
            output[base | a] = coefficient*v[j]
    return tuple(output)


def tangent_tables():
    overlaps = syntheses = range_tests = 0
    n, size = 4, 16
    for c, s in ANGLES:
        lam, overlap = c*c-s*s, 2*c*s
        words = [logical_word(n, y, c, s) for y in range(size)]
        dual = [scaled(overlap**(-n), detecting_word(n, y, c, s)) for y in range(size)]
        assert all(dot(words[x], dual[y]) == (x == y) for x in range(size) for y in range(size))
        for word in range(size):
            for i in range(n):
                target = tangent(n, word, i, c, s)
                for y in range(size):
                    distance = ((word ^ y) & ~(1 << i)).bit_count()
                    expected = -overlap * bool((word ^ y) & (1 << i)) * lam**distance
                    assert dot(words[y], target) == expected
                    overlaps += 1
            # Seven ternaries pin the first three bits to one legal pattern.
            for i in range(3):
                total = (Q(0),)*size
                for f in range(8):
                    if not (word ^ f) & (1 << i):
                        continue
                    # Local dual table times the unmodified fourth-site background.
                    mismatch = (((word ^ f) & 7) & ~(1 << i)).bit_count()
                    local = [(s, spin(f, j)*c) for j in range(3)] + [(c, spin(word, 3)*s)]
                    component = scaled(-lam**mismatch/overlap**2, tensor(local))
                    assert project_clause(component, 7, f, c, s) == component
                    total = add(total, component)
                    range_tests += 1
                assert total == tangent(n, word, i, c, s)
                syntheses += 1
        # A different gadget derives y=0 from x=0 and y=>x. The implication uses
        # two genuine ternaries, indexed by the free dummy z. The multiplier on
        # the unit failure varies on the target y, which is outside its scope.
        for word in (0, 4, 8, 12):
            clauses = [(1, 1), (7, 2), (7, 6)]
            components = [(Q(0),)*size for _ in clauses]
            for y in range(size):
                unit_term = int(y & 3 == 3)
                ternary_terms = [int(y & 7 == f) for _, f in clauses[1:]]
                terms = [unit_term] + ternary_terms
                assert sum(terms) == bool(y & 2)
                weight = -overlap * lam**(((word ^ y) & ~2).bit_count())
                for j, multiplier in enumerate(terms):
                    components[j] = add(components[j], scaled(weight*multiplier, dual[y]))
            total = (Q(0),)*size
            for component, (scope, f) in zip(components, clauses):
                assert project_clause(component, scope, f, c, s) == component
                assert any(component)
                total = add(total, component)
                range_tests += 1
            assert total == tangent(n, word, 1, c, s)
            syntheses += 1
    return overlaps, syntheses, range_tests


def clause_products():
    sandwiches = commuting = gaps = 0
    n, size = 4, 16
    # Unit/ternary, two overlapping ternaries, disjoint units and full-scope pair.
    cases = [(1, 7), (1, 14), (7, 14), (7, 7), (1, 2)]
    for c, s in ANGLES:
        lam = c*c-s*s
        for first, second in cases:
            # Same local pattern, and all inequivalent mismatch subsets on the overlap.
            for wrong in range(size):
                if wrong & ~(first & second):
                    continue
                f, g = first & 5, (first & 5) ^ wrong
                combined = (f & first) | (g & (second & ~first))
                factor = lam**(2*wrong.bit_count())
                for x in range(size):
                    unit = tuple(Q(x == y) for y in range(size))
                    def pe(vec):
                        return project_clause(vec, first, f, c, s)
                    def pf(vec):
                        return project_clause(vec, second, g, c, s)
                    projected = project_clause(unit, first | second, combined, c, s)
                    assert pe(pf(pe(unit))) == scaled(factor, projected)
                    sandwiches += 1
                    if not wrong:
                        assert pe(pf(unit)) == pf(pe(unit)) == projected
                        commuting += 1
        for f, g in combinations(range(8), 2):
            # Two rank-one whole-scope terms have genuine positive gap 1-|<e|f>|.
            e, h = detecting_word(3, f, c, s), detecting_word(3, g, c, s)
            overlap = dot(e, h)
            assert overlap == (-lam)**((f ^ g).bit_count())
            low = add(e, scaled(-1 if overlap > 0 else 1, h))
            action = add(scaled(dot(e, low), e), scaled(dot(h, low), h))
            assert dot(low, low) > 0 and action == scaled(1-abs(overlap), low)
            gaps += 1
    return sandwiches, commuting, gaps


def guarded_bell():
    dark = 0
    # Omit the common Bell normalization sqrt(2) to keep all entries rational.
    for c, s in ANGLES:
        equal_plus = logical_word(2, 0, c, s)
        equal_minus = logical_word(2, 3, c, s)
        bell = (Q(0), Q(1), Q(1), Q(0))
        assert add(equal_plus, scaled(-1, equal_minus)) == scaled(2*c*s, bell)
        for spectator in range(4):
            state = tuple(bell[word & 3] * int(word >> 2 == spectator) for word in range(16))
            for guard in (1, 2):  # forbidden 01 or 10 on the two equal wires
                for scope, row in [(3, guard), (7, guard), (7, guard | 4),
                                   (11, guard), (11, guard | 8)]:
                    assert not any(project_clause(state, scope, row, c, s))
                    dark += 1
    return dark


def color_blocks(rows, forbidden, t):
    """Rank-one violating directions in the four-site computational register."""
    blocks = []
    seen = set()
    for base in range(16):
        if base in seen:
            continue
        sites = [base, base ^ rows[0], base ^ rows[1], base ^ rows[0] ^ rows[1]]
        signs = [(-1)**((h & forbidden).bit_count()) for h in range(4)]
        detector = [s*t**(-x.bit_count()) for x, s in zip(sites, signs)]
        blocks.append((sites, detector))
        seen.update(sites)
    assert len(seen) == 16 and len(blocks) == 4
    return blocks


def block_energy(vec, blocks):
    return sum(dot([vec[x] for x in sites], detector)**2/dot(detector, detector)
               for sites, detector in blocks)/dot(vec, vec)


def check_root_triangle(endpoint, tilted, distance_squared):
    # sqrt(endpoint) <= sqrt(tilted)+sqrt(distance_squared), with no floating point.
    cross = endpoint-tilted-distance_squared
    assert cross <= 0 or cross**2 <= 4*tilted*distance_squared


def color_endpoints():
    def test_value(word, rows):
        return sum(((word & row).bit_count() % 2) << i for i, row in enumerate(rows))

    edges = (5, 10)
    vertex_a, vertex_b = (1, 2), (4, 8)
    walsh = [tuple((-1)**((word & x).bit_count()) for x in range(16)) for word in range(16)]
    # Include pure words, coherent signed amplitudes, and a nontrivial mixed state.
    localized = tuple(Q(x == 5) for x in range(16))
    signed = tuple(Q((3*x+4) % 7-3) for x in range(16))
    tilted_input = tuple(a+b for a, b in zip(walsh[3], scaled(Q(1, 4), signed)))
    states = [[(Q(1), vec)] for vec in (walsh[0], walsh[6], localized, signed, tilted_input)]
    states.append([(Q(1, 3), tilted_input), (Q(2, 3), signed)])
    families = [[(vertex_a, 0), (vertex_b, 0), (edges, 0)],
                [(vertex_a, b) for b in range(4)]+[(edges, 1), (vertex_b, 2)]]
    orbit_checks = word_loss_checks = positive_cross_terms = 0
    for t in (Q(1, 5), Q(3, 4), Q(15, 16), Q(1)):
        tables = {}
        single = (1+t)**2/(2*(1+t*t))
        even = (1+t*t)**2/(2*(1+t**4))
        for rows, forbidden in product((vertex_a, vertex_b, edges), range(4)):
            blocks = color_blocks(rows, forbidden, t)
            endpoint_blocks = color_blocks(rows, forbidden, Q(1))
            cosines_squared = []
            for (sites, detector), (_, endpoint_detector) in zip(blocks, endpoint_blocks):
                # Independent verification against all sixteen tilted words identifies
                # the projector: its rank is four, the number of forbidden words.
                for word, signs in enumerate(walsh):
                    overlap = dot(detector, [signs[x]*t**x.bit_count() for x in sites])
                    assert bool(overlap) == (test_value(word, rows) == forbidden)
                cosine_squared = dot(detector, endpoint_detector)**2 / (
                    dot(detector, detector)*dot(endpoint_detector, endpoint_detector))
                cosines_squared.append(cosine_squared)
                even_pairs = sum((sites[0] & r).bit_count() % 2 == 0 for r in rows)
                predicted = even**even_pairs if rows == edges else single**2
                assert cosine_squared == predicted
                orbit_checks += 1
            worst_squared = (even if rows == edges else single)**2
            assert min(cosines_squared) == worst_squared
            tables[rows, forbidden] = blocks, endpoint_blocks, 1-worst_squared
        for family in families:
            losses = [sum(test_value(word, r) == b for r, b in family) for word in range(16)]
            for state in states:
                endpoint = tilted = direct = Q(0)
                for weight, vec in state:
                    direct += weight*sum(loss*dot(vec, signs)**2 for loss, signs in zip(losses, walsh))/(
                        16*dot(vec, vec))
                    for test in family:
                        at_t, at_one, _ = tables[test]
                        endpoint += weight*block_energy(vec, at_one)
                        tilted += weight*block_energy(vec, at_t)
                assert endpoint == direct
                mean_endpoint, mean_tilted = endpoint/len(family), tilted/len(family)
                mean_distance = sum(tables[test][2] for test in family)/len(family)
                check_root_triangle(mean_endpoint, mean_tilted, mean_distance)
                positive_cross_terms += mean_endpoint > mean_tilted+mean_distance
                word_loss_checks += 1
    assert positive_cross_terms > 0
    return orbit_checks, word_loss_checks


if __name__ == "__main__":
    overlaps, syntheses, ranges = tangent_tables()
    products_checked, compatible, gaps = clause_products()
    print(f"Verified {overlaps} tangent overlaps, {syntheses} exact tangent syntheses, "
          f"and {ranges} clause-range memberships.")
    print(f"Verified {products_checked} projector sandwiches, {compatible} compatible products, "
          f"and {gaps} exact two-clause gaps.")
    print(f"Verified {guarded_bell()} guarded Bell-dark actions.")
    orbit_checks, word_loss_checks = color_endpoints()
    print(f"Verified {orbit_checks} color-orbit endpoint cosines and {word_loss_checks} "
          "word-loss inequalities against direct Walsh measurement.")
