"""Independent weighted seed enumeration and literal signed-word checks on two layouts."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

from check_fair_radius_one_rules_on_registered_sat_stars import scaled_socket
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_sharp_curvature_of_optimized_sat_banks import negative_radius
from check_sources_shared_by_all_sites_of_a_signed_sat_pivot import (
    LocalTables, fallback_owners, shared_draw, signed_fallback, star_incidence,
)
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    DEGREE, PRE_JOIN_FRACTION, REPAIR, conditioned_rate,
)
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from regular_socket_lifts_of_balanced_pivot_rows import parameters_at_rate


Z, T = (1, 2, 3), (1, 2)
ROOTS = tuple(product(range(2), repeat=2))


def value(rule, u, v, z, t):
    return (rule >> (12 * u + 6 * v + 2 * z + t)) & 1


def variance(rule):
    energy_z = energy_t = residual = mean = F(0)
    for u, v in ROOTS:
        probabilities = [[value(rule, u, v, z, t) for t in range(2)] for z in range(3)]
        at_z = [F(sum(w * x for w, x in zip(T, row)), sum(T)) for row in probabilities]
        at_t = [F(sum(Z[z] * probabilities[z][t] for z in range(3)), sum(Z)) for t in range(2)]
        m = sum(w * x for w, x in zip(Z, at_z)) / sum(Z)
        mean += m / 4
        residual += m * (1 - m) / 4
        energy_z += sum(w * (x - m) ** 2 for w, x in zip(Z, at_z)) / (4 * sum(Z))
        energy_t += sum(w * (x - m) ** 2 for w, x in zip(T, at_t)) / (4 * sum(T))
    return mean, residual, energy_z, energy_t


def finite_rules():
    rng = Random(912763)
    rules = []
    while len(rules) < 8:
        rule = rng.getrandbits(24)
        m, h, a, b = variance(rule)
        if m == F(1, 2) and 0 < a and 0 < b and a + b < h < F(1, 4):
            rules.append(rule)
    return rules


def row_atoms(pair, signs, shared):
    """Two true site roots are seen by both endpoints; only the pivot copies vary."""
    seeds = [(shared, shared, 1)] if shared is not None else [
        (z, y, Z[z] * Z[y]) for z, y in product(range(3), repeat=2)
    ]
    atoms = []
    for (u, v), (a, b), (z, y, w) in product(ROOTS, ROOTS, seeds):
        left = value(pair[0], u, v, z, a) ^ signs[0]
        right = value(pair[1], v, u, y, b) ^ signs[1]
        atoms.append((left + 2 * right, w * T[a] * T[b]))
    return atoms


def histogram(banks, grouped):
    laws = []
    for bank in banks:
        if grouped:
            counts = Counter()
            for bits, weight in bank:
                counts[bits] += weight
            bank = counts.items()
        laws.append(bank)
    b = len(banks) // 2
    hist = [Counter(), Counter()]
    for outcome in product(*laws):
        bits, weights = zip(*outcome)
        measure = 1
        for w in weights:
            measure *= w
        for flip, bad in ((0, 3), (1, 0)):
            score = min(bits[:b].count(bad), bits[b:].count(bad))
            hist[flip][score] += measure
    return tuple(tuple(F(h[i], sum(h.values())) for i in range(b + 1)) for h in hist)


def compare_nonuniform(rules, signs):
    b = len(rules) // 4
    def rows(z):
        return [row_atoms(rules[i:i + 2], signs[i:i + 2], z) for i in range(0, len(rules), 2)]

    actual = [[F(0)] * (b + 1) for _ in range(2)]
    expanded = 0
    for z, w in enumerate(Z):
        banks = rows(z)
        hist = histogram(banks, False)
        assert hist == histogram(banks, True)
        for flip, row in enumerate(hist):
            for i, mass in enumerate(row):
                actual[flip][i] += F(w, sum(Z)) * mass
        expanded += 16 ** (2 * b)
    split = histogram(rows(None), True)
    if b == 1:
        assert split == histogram(rows(None), False)
        expanded += 144 ** 2
    paid = sum(variance(rule)[2] for rule in rules)
    _, radius = negative_radius(b)
    means = []
    for truth, base in zip(actual, split):
        assert sum(truth) == sum(base) == 1
        e = sum(i * x for i, x in enumerate(truth))
        s = sum(i * x for i, x in enumerate(base))
        assert -radius * paid / 2 <= e - s <= F(2 * b + 1, 2) * paid
        means.append((e, s))
    assert means[0][1] == means[1][1]
    return tuple(means), expanded


def collision_control():
    # A second pivot reaches the first endpoint in each of the focal pivot's banks.
    # Work in literal-false coordinates, so the two sharing endpoints have opposite phases.
    actual = split = F(0)
    charge = F(0)
    for a, b in ROOTS:
        # Condition first on both exterior roots. The focal pivot has zero influence.
        prior = [F(1, 2), a, F(1, 2), b]
        split += prior[0] * a * prior[2] * b / 4
        for z in range(2):
            posterior = [z, a, 1 - z, b]
            actual += F(min(posterior[0] * a, posterior[2] * b), 8)
            charge += sum((x - y) ** 2 for x, y in zip(posterior, prior)) / 8
    assert (actual, split, charge) == (0, F(1, 16), F(1, 2))
    return actual, split, charge


def exposure_orders():
    """Account for every conditional increment with several external shared pivots."""
    access = ((0, 1, 2), (0, 2, 3), (0, 1, 3), (0, 2))
    weights = (Z, (1, 3), (3, 2), (1, 4))
    rng = Random(556909)
    lookup = []
    for parents in access:
        size = 4 * prod(len(weights[i]) for i in parents)
        lookup.append([rng.randrange(2) for _ in range(size)])
    _, radius = negative_radius(1)
    charges = comparisons = 0
    outside_decreases = 0
    for u in product(range(2), repeat=4):
        data = []
        for z in product(*(range(len(w)) for w in weights)):
            measure = prod(w[t] for w, t in zip(weights, z))
            bits = []
            for v, parents in enumerate(access):
                index = 2 * u[v] + u[v ^ 1]
                for i in parents:
                    index = index * len(weights[i]) + z[i]
                bits.append(lookup[v][index] ^ (v == 1))
            data.append((z, measure, bits))
        for order in permutations(range(4)):
            def descend(atoms, depth):
                nonlocal charges, comparisons, outside_decreases
                mass = sum(w for _, w, _ in atoms)
                means = [F(sum(w * bits[v] for _, w, bits in atoms), mass) for v in range(4)]
                scores = [prod(means), prod(1 - x for x in means)]
                if depth == len(order):
                    assert len(atoms) == 1
                    return mass, means, scores, [F(0)] * 4
                q = order[depth]
                children = defaultdict(list)
                for atom in atoms:
                    children[atom[0][q]].append(atom)
                parts = [descend(group, depth + 1) for group in children.values()]
                energy = [sum(w * (m[v] - means[v]) ** 2 for w, m, _, _ in parts) / mass
                          for v in range(4)]
                for v in range(4):
                    assert sum(w * m[v] for w, m, _, _ in parts) / mass == means[v]
                    if q not in access[v]:
                        assert energy[v] == 0
                k = sum(q in parents for parents in access)
                for flip in (0, 1):
                    change = sum(w * score[flip] for w, _, score, _ in parts) / mass - scores[flip]
                    assert -min(radius, k - 1) * sum(energy) / 2 <= change <= (k - 1) * sum(energy) / 2
                    outside_decreases += int(q != 0 and change < 0)
                    comparisons += 1
                charges += sum(e > 0 for e in energy)
                total = [energy[v] + sum(w * past[v] for w, _, _, past in parts) / mass
                         for v in range(4)]
                assert total == [x * (1 - x) for x in means]
                return mass, means, scores, total

            descend(data, 0)
    assert outside_decreases > 0
    return comparisons, charges, outside_decreases


def signed_star_cost(rows, word, flip):
    by_pivot = defaultdict(lambda: [0, 0])
    for p, a, b in rows:
        if all((word[abs(x)] ^ flip) == int(x < 0) for x in (a, b)):
            by_pivot[abs(p)][int(p < 0)] += 1
    return sum(min(bank) for bank in by_pivot.values())


def score_original(path, wire, vertices, exterior):
    scores = []
    for flip in (0, 1):
        predicted = signed_star_cost(wire.raw.rows, exterior, flip)
        packed, returned = wire.word(exterior, flip)
        bits = bytearray([2]) * (wire.anchor + packed.private_bits.size + 1)
        for name in sorted(vertices):
            bits[name] = packed[name]
        assert all(bits[x] in (0, 1) for x in vertices)
        assert all(bits[v] == exterior[v] ^ flip for v in exterior)
        literal = 0
        for a, b, c in iter_unpack('<iii', path.read_bytes()):
            literal += (bits[abs(a)] != (a > 0) and bits[abs(b)] != (b > 0)
                        and bits[abs(c)] != (c > 0))
        assert literal == returned == predicted
        scores.append(literal)
    return tuple(scores)


def original_files():
    totals = 0
    with TemporaryDirectory() as folder:
        for name, raw in [('socket', scaled_socket()), ('fallback', signed_fallback(60))]:
            seen = []
            for decorated in (False, True):
                path = Path(folder) / f'{name}-{int(decorated)}.i32'
                digest = write_native(path, raw, decorated)
                wire = PackedNative(path)
                vertices = set(abs(x) for row in iter_unpack('<iii', path.read_bytes()) for x in row)
                stars, sites = star_incidence(wire.raw.rows)
                roster = {p: {abs(x) for _, a, b in star for x in (a, b)} for p, star in stars.items()}
                intersections = [len(roster[p] & roster[q]) for p in roster for q in roster if p < q]
                rng = Random(7712)
                if name == 'socket':
                    assert max(intersections) == 1
                    graph = defaultdict(set)
                    for _, a, b in wire.raw.rows:
                        graph[abs(a)].add(abs(b))
                        graph[abs(b)].add(abs(a))
                    old_pure = LocalTables(graph, sites, False)
                    for _ in range(4):
                        old_pure.draw(rng)
                    candidate = LocalTables(graph, sites, True).draw(rng)
                    expected = (332, 344)
                else:
                    owners = fallback_owners(wire.raw.rows)
                    supplied = {p for p, _ in owners.values()}
                    outside_only = 0
                    for p, rows in stars.items():
                        hits = [(owners[abs(a)] if abs(a) in owners else owners[abs(b)])
                                for _, a, b in rows]
                        source, = {q for q, _ in hits}
                        if source != p:
                            assert len(roster[p] & roster[source]) >= 30
                            outside_only += 1
                        factors = {phase ^ ((a if abs(a) in owners else b) < 0) ^ (signed < 0)
                                   for (signed, a, b), (_, phase) in zip(rows, hits)}
                        assert len(factors) == 1
                    assert outside_only == len(stars) - len(supplied) == 118
                    candidate = shared_draw(sites, owners, rng)
                    expected = (0, 0)
                scores = score_original(path, wire, vertices, candidate)
                assert scores == expected
                seen.append(scores)
                total = 2 * len(wire.rows)
                totals += total
                print(name, 'decorated' if decorated else 'bare', digest, 'scores', scores,
                      'maximum intersection', max(intersections), 'physical evaluations', total)
            assert seen[0] == seen[1]
    return totals


def check():
    rate = conditioned_rate(DEGREE, PRE_JOIN_FRACTION)[0]
    lengths = []
    for base in (2, 129, 2 ** 65, 2 ** 280):
        copies, girth, repairs = parameters_at_rate(base, DEGREE, REPAIR, rate, True, 60 * base)
        assert girth >= 8 and copies % DEGREE == 0 and repairs > 0
        lengths.append(girth)
    mu = F(405989817103029675, 2 ** 57)
    lo, hi = negative_radius(15)
    allowed = (mu - F(45, 16)) * (2 * DEGREE) / 15
    assert F(21710257, 10000) < allowed - hi < allowed - lo < F(21710258, 10000)
    print('Registered symbolic repair lengths and collision allowance', lengths, float(allowed - hi))
    rules = finite_rules()
    cases = 0
    for signs in product(range(2), repeat=4):
        _, n = compare_nonuniform(rules[:4], signs)
        cases += n
    signs = (1, 1, 0, 1, 0, 0, 1, 0)
    means, n = compare_nonuniform(rules, signs)
    cases += n
    assert means[0][0] != means[1][0] and all(a != s for a, s in means)
    print('Nonuniform eight-site actual/split means, expanded joint atoms', means, cases)
    print('Two-bank collision: true, fully split, external-source energy', collision_control())
    print('Ordered conditional comparisons, positive charges, negative outside-source changes', exposure_orders())
    print('Total independent literal evaluations', original_files())


if __name__ == '__main__':
    check()
