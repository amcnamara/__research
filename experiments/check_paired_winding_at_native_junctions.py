"""Exact local LPs, source promises and named native draws for paired winding."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod
from random import Random

import networkx as nx

from check_affine_xor_path_evidence import direct_loss
from check_sat_loss_at_five_row_junctions import print_native
from check_winding_at_signed_five_row_junctions import conditional_atom
from paired_winding_at_native_junctions import (
    PairedWindingJunctions, as_index, complementary_rows,
    polygon_edges, windable, winding_products,
)
from perfect_fano_winding import coherent_endpoint_counts, correction_weights, half_words, integer_weights
from winding_at_signed_five_row_junctions import BITS, COLD, TRIPLES, floor_log2, thermal_table


BAD = (1, 2, 4)
EDGES = tuple(combinations(range(4), 2))


def independent_bases():
    """Enumerate full-rank column bases of the 4-by-6 unoriented incidence matrix."""
    bases = []
    for columns in combinations(EDGES, 4):
        a = [[F(i in edge) for edge in columns] + [F(i == j) for j in range(4)]
             for i in range(4)]
        for j in range(4):
            pivot = next((i for i in range(j, 4) if a[i][j]), None)
            if pivot is None:
                break
            a[j], a[pivot] = a[pivot], a[j]
            a[j] = [v / a[j][j] for v in a[j]]
            for i in range(4):
                if i != j:
                    a[i] = [u - a[i][j] * v for u, v in zip(a[i], a[j])]
        else:
            assert all((2 * v).denominator == 1 for row in a for v in row[4:])
            bases.append(tuple(tuple(int(2 * v) for v in row[4:]) for row in a))
    return tuple(bases)


BASES = independent_bases()


def feasible_from_basis(degrees):
    return any(all(sum(c * d for c, d in zip(row, degrees)) >= 0 for row in matrix)
               for matrix in BASES)


def integer_h(dec):
    raw = integer_weights(thermal_table(dec))
    g = gcd(*raw)
    return tuple(v // g for v in raw)


def signature(corners, h):
    return tuple(prod(h[(x ^ c).bit_count()] for c in corners) for x in range(8))


def contract(left, right, frame=0, field=(1, 1)):
    return tuple(sum(field[z] * left[2 * (x >> 2) + z] * right[4 * (z ^ frame) + (x & 3)]
                     for z in BITS) for x in range(16))


def interacting_pairs(w):
    return sum(any(w[x] * w[x ^ a ^ b] != w[x ^ a] * w[x ^ b]
                   for x in range(16) if not x & (a | b))
               for a, b in combinations((1, 2, 4, 8), 2))


def ratio_floor(numerator, denominator):
    bits = numerator.bit_length() - denominator.bit_length()
    return bits - int(numerator << max(0, -bits) < denominator << max(0, bits))


def local_scan():
    polygons = witnesses = failures = 0
    deficit_floors = []
    for dec, frame in product(BITS, repeat=2):
        h = integer_h(dec)
        left = signature(BAD, h)
        counts = Counter()
        minimum = 0
        for selection in range(1, 256):
            right = signature([c for c in range(8) if selection >> c & 1], h)
            glued = contract(left, right, frame)
            rows = tuple(winding_products(glued))
            assert len(rows) == 10
            feasible = []
            max_excess = 0
            for row in rows:
                passed = feasible_from_basis(row)
                assert passed == (2 * max(row) <= sum(row))
                feasible.append(passed)
                if passed:
                    edges = polygon_edges(row)
                    assert all(sum(v for edge, v in edges.items() if i in edge) == 2 * row[i]
                               for i in range(4))
                    witnesses += 1
                else:
                    max_excess = max(max_excess, 2 * max(row) - sum(row))
                    failures += 1
                polygons += 1
            bad_partner = not windable(right)
            passed = all(feasible)
            counts[bad_partner, passed] += 1
            if passed:
                counts["six interactions"] += interacting_pairs(glued) == 6
            elif bad_partner:
                minimum = min(minimum, ratio_floor(max_excess, sum(glued) ** 2))
        assert (counts[False, True], counts[False, False], counts[True, False],
                counts[True, True], counts["six interactions"]) == (53, 86, 116, 0, 28)
        deficit_floors.append(minimum)
    return polygons, witnesses, failures, deficit_floors


def certify_orbits():
    count = 0
    for arity in (3, 4):
        for mask, words in complementary_rows(arity):
            sites = [1 << i for i in range(arity) if mask >> i & 1]
            pairs = set()
            for a, b in combinations(sites, 2):
                flip = a | b
                for i, word in enumerate(words):
                    changed = word ^ flip
                    j = words.index(min(changed, changed ^ mask))
                    assert i != j
                    pairs.add(tuple(sorted((i, j))))
            assert pairs == set(EDGES)
            count += len(pairs)
    return count


def internal_field_controls():
    floors, failures = {}, {}
    for dec in BITS:
        h = integer_h(dec)
        base = signature(BAD, h)
        odds = F(h[0] * h[1], h[2] * h[3])
        for frame in BITS:
            seq = []
            for depth in (0, 1, 2, 3, 4, 22):
                glued = contract(base, base, frame, (odds.denominator ** depth, odds.numerator ** depth))
                slacks = [sum(row) - 2 * max(row) for row in winding_products(glued)]
                seq.append(sum(s < 0 for s in slacks))
                assert interacting_pairs(glued) == 6
                if depth in (4, 22):
                    assert min(slacks) > 0
            expected = [4, 9, 9, 1, 0, 0] if not frame else [9, 5, 2, 0, 0, 0]
            assert seq == expected
            failures[dec, frame] = seq
        base_deficit = base[0] * base[7] - 3 * base[1] * base[6]
        assert base_deficit > 0
        for depth in (4, 22):
            smallest = 0
            for weights in product(range(3), repeat=3):
                factors = [(base[(1 << w) - 1], base[(1 << (w + 1)) - 1]) for w in weights]
                factors[2] = (factors[2][0] * odds.denominator ** depth,
                              factors[2][1] * odds.numerator ** depth)
                total = sum(base[as_index(x)] * prod(u[b] for u, b in zip(factors, x)) for x in TRIPLES)
                deficit = base_deficit * prod(a * b for a, b in factors)
                smallest = min(smallest, ratio_floor(deficit, total * total))
            floors[dec, depth] = smallest
    return failures, floors


def field_interval():
    """Positive quadratic Bernstein coefficients for every field up to rho**4."""
    checks = 0
    for dec, frame, dominant in product(BITS, repeat=3):
        h = integer_h(dec)
        base = signature(BAD, h)
        rho = F(h[0] * h[1], h[2] * h[3])
        a, b = rho.numerator ** 4, rho.denominator ** 4
        p = contract(base, base, frame, tuple(int(z == dominant) for z in BITS))
        q = contract(base, base, frame, tuple(int(z != dominant) for z in BITS))
        for mask, words in complementary_rows(4):
            constant = [p[x] * p[x ^ mask] for x in words]
            linear = [p[x] * q[x ^ mask] + q[x] * p[x ^ mask] for x in words]
            quadratic = [q[x] * q[x ^ mask] for x in words]
            for j in range(4):
                c0, c1, c2 = (sum(row) - 2 * row[j] for row in (constant, linear, quadratic))
                assert min(c0, 2 * b * c0 + a * c1, b * b * c0 + a * b * c1 + a * a * c2) > 0
                checks += 3
    return checks


def tile_layout(side, far=False, light=False):
    """A split square torus. Each A takes incoming ports, each B outgoing ports."""
    volume = side * side
    rows, matching, scopes = [], [], []
    def site(i, j):
        return (i % side) * side + j % side
    for i, j in product(range(side), repeat=2):
        n = site(i, j)
        z = 2 * volume + n + 1
        matching.append(z)
        left = (site(i - 1, j) + 1, volume + site(i, j - 1) + 1, z)
        right = (z, n + 1, volume + n + 1)
        scopes.extend((left, right))
        if light:
            patterns = (BAD, (1,))
        else:
            wrong_right = 0 if far else 1
            patterns = (BAD + tuple(c for c in range(8) if c & 1) * 13,
                        BAD + tuple(c for c in range(8) if c >> 2 == wrong_right) * 9)
        for scope, corners in zip((left, right), patterns):
            for c in corners:
                rows.append(tuple(-v if bit else v for v, bit in zip(scope, TRIPLES[c])))
    return tuple(rows), tuple(matching), tuple(scopes)


def minimum_word(rows, source, dec):
    anchor, last, blocks = print_native(rows, dec)
    word = source | {anchor: 0}
    cursor = anchor
    for row in rows:
        truth = [source[abs(lit)] ^ (lit < 0) for lit in row]
        first = next((i for i, b in enumerate(truth) if b), -1)
        v = word[anchor]
        for j in range(3):
            nxt = v ^ (j == first)
            word[cursor + 1], word[cursor + 2], word[cursor + 3] = nxt, 1, 1
            cursor += 3
            if dec:
                cursor += 1
                word[cursor] = 1 - v
            v = nxt
        cursor += 1
        word[cursor] = 0
    assert cursor == last and sum(direct_loss(block, word) for block in blocks) == direct_loss(rows, source)
    return sum(map(len, blocks))


def native_geometry():
    checks = native_rows = 0
    for side in (2, 4, 7):
        volume = side * side
        for far in BITS:
            rows, match, scopes = tile_layout(side, far)
            assert len(rows) == 94 * volume
            G = nx.Graph()
            for n, scope in enumerate(scopes):
                for v in scope:
                    G.add_edge(("scope", n), ("bit", v))
            assert nx.is_connected(G)
            assert all(G.degree["bit", z] == 2 for z in range(1, 3 * volume + 1))
            assert len(set(match)) == volume
            zero = {v: 0 for v in range(1, 3 * volume + 1)}
            assert direct_loss(rows, zero) == 9 * volume * far
            for dec in BITS:
                native_rows += minimum_word(rows, zero, dec)
            if side == 2:
                optimum = len(rows)
                for x in product(BITS, repeat=3 * volume):
                    optimum = min(optimum, direct_loss(rows, dict(zip(zero, x))))
                    checks += 1
                assert optimum == 9 * volume * far
    return checks, native_rows


def sum_original(original, scopes, match, hs, h, count, pins):
    """Contract independently scaled integer factors in the literal site's own port order."""
    tables = []
    scale = (hs[0] / h[0]) ** count
    for i, z in enumerate(match):
        ends = scopes[2 * i:2 * i + 2]
        free = sorted((set(ends[0]) | set(ends[1])) - {z} - pins.keys())
        values = {}
        for bits in product(BITS, repeat=len(free)):
            word = pins | dict(zip(free, bits))
            total = 0
            for internal in BITS:
                if z in pins and pins[z] != internal:
                    continue
                word[z] = internal
                total += prod(original[s][as_index(word[v] for v in s)] for s in ends)
            values[bits] = total
        common = gcd(*values.values())
        scale *= common
        tables.append((free, {key: value // common for key, value in values.items()}))
    external = sorted({v for scope, _ in tables for v in scope})
    total = 0
    for bits in product(BITS, repeat=len(external)):
        word = dict(zip(external, bits))
        total += prod(table[tuple(word[v] for v in scope)] for scope, table in tables)
    return (1 << (count + 1)) * scale * total


def rounded_chain():
    rows, _, scopes = tile_layout(2, light=True)
    checks = atoms = 0
    for dec in BITS:
        law = PairedWindingJunctions(rows[:4], dec, [scopes[0][-1]], t=F(1, 2)).boundary
        for state in half_words(law):
            for a, b in combinations(range(8), 2):
                other = state ^ (1 << a) ^ (1 << b)
                if law.defects(other) <= 2:
                    assert law.weight(state) * law.acceptance(state, other) == (
                        law.weight(other) * law.acceptance(other, state))
                    checks += 1
        endpoint = coherent_endpoint_counts(law, 48, 10)
        residual = correction_weights(law, endpoint, 1)
        target = [law.weight(law.coherent_mask(i)) for i in range(16)]
        for mass, rem, raw in zip(endpoint, residual, target):
            assert (F(mass, sum(endpoint)) + F(rem, sum(residual))) / 2 == raw / sum(target)
            atoms += 1
    return checks, atoms


def native_sampling():
    rng = Random(2337)
    totals, draws, conditional_weights = [], 0, 0
    for dec in BITS:
        # Compare all microscopic conditional factors on a genuine failing/passable pair.
        rows, _, scopes = tile_layout(2, light=True)
        two = rows[:4]
        z = scopes[0][-1]
        local = PairedWindingJunctions(two, dec, [z])
        full = local.sample_exact(rng)
        conditional_atom(two, {v: full[v] for v in local.names}, full, dec, COLD)
        draws += 1
        for far in BITS:
            rows, match, scopes = tile_layout(2, far)
            model = PairedWindingJunctions(rows, dec, match)
            assert len(model.boundary.sites) == 8 and len(model.pairs) == 4
            # Independently project the literal source rows at both values of each hidden bit.
            hs = thermal_table(dec)
            h = integer_h(dec)
            original = {}
            for scope in scopes:
                group = [r for r in rows if set(map(abs, r)) == set(scope)]
                corners = [as_index(int(-v in r) for v in scope) for r in group]
                original[scope] = signature(corners, h)
            for j, pair in enumerate(model.pairs):
                ends = scopes[2 * j:2 * j + 2]
                for key, terms in pair.terms.items():
                    word = dict(zip(pair.external, key))
                    weights = []
                    for b in BITS:
                        word[pair.site] = b
                        weights.append(prod(original[s][as_index(word[v] for v in s)] for s in ends))
                    assert terms[0] * weights[1] == terms[1] * weights[0]
                    conditional_weights += 2
            full = model.sample_exact(rng)
            source = {v: full[v] for v in model.names}
            anchor, last, blocks = print_native(rows, dec)
            assert set(full) == model.names | set(range(anchor, last + 1))
            loss = direct_loss(rows, source)
            assert sum(direct_loss(b, full) for b in blocks) >= loss
            assert (32 * loss < 3 * len(rows)) == (not far)
            draws += 1
            z_total = model.relative_partition(F(1, 8), F(1, 20), rng)
            assert z_total == sum_original(original, scopes, match, hs, h, len(rows), {})
            totals.append((dec, far, floor_log2(z_total)))
            # Keep one external bit and one hidden bit fixed. The other hidden bits remain free.
            pins = {1: 1, match[0]: 1}
            conditioned = PairedWindingJunctions(rows, dec, match, pins)
            full = conditioned.sample_exact(rng)
            assert all(full[v] == b for v, b in pins.items())
            assert conditioned.relative_partition(F(1, 8), F(1, 20)) == sum_original(
                original, scopes, match, hs, h, len(rows), pins)
            draws += 1
        assert totals[-2][2] - totals[-1][2] - 1 > 18 * 376
    # Unknown matching, reordered source literals, and a boundary larger than direct enumeration.
    rows, _, scopes = tile_layout(3, light=True)
    permuted = tuple(tuple(reversed(row)) for row in reversed(rows))
    found = PairedWindingJunctions(permuted)
    assert len(found.boundary.sites) > 10
    assert found.boundary.schedule(F(1, 8))[1] > 0
    return totals, draws, conditional_weights, len(found.matching)


if __name__ == "__main__":
    print("flip orbits and nonsingular K4 bases", certify_orbits(), len(BASES), flush=True)
    print("independent LPs, constructive and rejected rows, normalized deficit floors", local_scan(), flush=True)
    print("field tests and exterior conditional deficit floors", internal_field_controls(), flush=True)
    print("positive Bernstein coefficients in both internal orientations", field_interval(), flush=True)
    print("complete source losses and literal minimum rows", native_geometry(), flush=True)
    print("native detailed-balance identities and exact corrected atoms", rounded_chain(), flush=True)
    print("native partition floors, full draws, internal weights, recovered matching", native_sampling(), flush=True)
