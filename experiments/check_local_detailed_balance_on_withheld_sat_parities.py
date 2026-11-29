"""Compare cold site moments, true spin-flip kernels, online updates and named native views."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from local_gibbs_views_on_signed_sat_prefixes import LocalGibbsPrefix
from local_parity_laws_for_many_clause_responders import row_basis
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target


WEIGHT = F(1, 256)
BIAS = F(255, 257)


def phase(bits):
    return -1 if bits.bit_count() % 2 else 1


def complete_stars(size):
    rows = [0] * size
    for j, (a, b) in enumerate(combinations(range(size), 2)):
        rows[a] |= 1 << j
        rows[b] |= 1 << j
    return rows


def cut_expectation(rows, length, labels, sites, weight=WEIGHT):
    """Full spin sum by the two possible sides of a complete-graph cut."""
    bias = (1 - weight) / (1 + weight)
    all_rows = (1 << len(rows)) - 1
    side = sum(1 << j for j in range(1, len(rows)) if sites & rows[0] & rows[j])
    if row_sum(rows, side) != sites:
        return F(0)
    choices = (side, side ^ all_rows)
    numerator = sum(phase(labels & f) * bias ** f.bit_count()
                    for f in choices if f < 1 << length)
    denominator = 1 + (phase(labels) * bias ** len(rows) if length == len(rows) else 0)
    return F(numerator, denominator)


def literal_equilibrium():
    rows = complete_stars(4)
    words = range(64)
    transforms = updates = atoms = 0
    for length in range(5):
        for labels in range(1 << length):
            losses = [sum(((x & row).bit_count() ^ (labels >> j)) & 1
                          for j, row in enumerate(rows[:length])) for x in words]
            mass = [256 ** (length - v) for v in losses]
            total = sum(mass)
            for sites in words:
                mean = F(sum(v * phase(sites & x) for x, v in enumerate(mass)), total)
                assert mean == cut_expectation(rows, length, labels, sites)
                transforms += 1
            # Recover each atom ratio from elementary moves, starting at the zero spin word.
            relative = [F(1)]
            for x in range(1, 64):
                step = x & -x
                old = x ^ step
                touched = [j for j, row in enumerate(rows[:length]) if row & step]
                exponent = sum(phase(rows[j] & old) * phase(labels & (1 << j)) for j in touched)
                relative.append(relative[old] * WEIGHT ** exponent)
                assert relative[x] * mass[0] == mass[x]
                atoms += 1
            for a, b in combinations(range(6), 2):
                moves = (0, 1 << a, 1 << b, (1 << a) | (1 << b))
                for x in words:
                    orbit = [x ^ move for move in moves]
                    denominator = sum(mass[y] for y in orbit)
                    assert sum(F(mass[y] * mass[x], denominator) for y in orbit) == mass[x]
                    updates += 1
    return transforms, updates, atoms


def row_fourier(values):
    """Expand a function of the touched signed checks in their Walsh characters."""
    return [sum(v * phase(a & e) for e, v in enumerate(values)) / len(values)
            for a in range(len(values))]


def full_face_checks(rows, labels, rng):
    count = len(rows)
    site_count = max(rows).bit_length()
    assert count == 61 and all(r.bit_count() == 60 for r in rows)
    assert all((a & b).bit_count() == 1 for a, b in combinations(rows, 2))
    assert row_sum(rows, (1 << count) - 1) == 0
    # k <= 5 rows have k(61-k) private sites, strictly more than 55k.
    local = [LocalGibbsPrefix(rows[:j], labels & ((1 << j) - 1), site_count, 5)
             for j in range(count + 1)]
    bayes = flips = uphill = comparisons = 0
    indices = list(range(count))
    rng.shuffle(indices)
    for j in range(count):
        old, new = local[j:j+2]
        next_sign = phase(labels & (1 << j))
        for mask in (0, rows[j], rows[indices[0]], rows[indices[1]],
                     rows[j] ^ rows[indices[2]], 1 << rng.randrange(site_count)):
            assert old.moment(rows[j]) == 0
            if (mask ^ rows[j]).bit_count() <= old.max_sites:
                assert new.moment(mask) == old.moment(mask) + BIAS * next_sign * old.moment(mask ^ rows[j])
                bayes += 1
        assert cut_expectation(rows, j, labels, rows[j]) == (
            phase(labels & ((1 << j) - 1)) * BIAS ** 60 if j == 60 else 0)
        for a, b, c in (rng.sample(indices, 3) for _ in range(4)):
            for move in (rows[a] & rows[b], (rows[a] & rows[b]) ^ (rows[b] & rows[c])):
                incident = [k for k in range(j) if phase(rows[k] & move) == -1]
                h = len(incident)
                touched = [rows[k] for k in incident]
                target = sum(((labels >> k) & 1) << i for i, k in enumerate(incident))
                ratios = [WEIGHT ** (h - 2*e.bit_count()) for e in range(1 << h)]
                ratio_coef = row_fourier(ratios)
                jump_coef = row_fourier([r / (1 + r) for r in ratios])
                terms = [row_sum(touched, v) for v in range(1 << h)]
                for obs in (0, move, rows[j], rows[a], rows[b], rows[c], rows[a] ^ rows[b]):
                    if any((obs ^ term).bit_count() > old.max_sites for term in terms):
                        continue
                    basis = [phase(v & target) * old.moment(obs ^ term) for v, term in enumerate(terms)]
                    changed = phase(obs & move)
                    assert sum(c * x for c, x in zip(ratio_coef, basis)) == changed * old.moment(obs)
                    jump = sum(c * x for c, x in zip(jump_coef, basis))
                    assert changed * jump == jump
                    flips += 1
                    uphill += int(changed == -1 and old.moment(obs) != 0)
    final = local[-1]
    gram_indices = [0, *rows[:28], rows[60], 1]
    for a in gram_indices:
        for b in gram_indices:
            sites = a ^ b
            expected = F(0)
            if a == b:
                expected = F(1)
            elif a != 1 and b != 1:
                factors = [rows.index(row) for row in (a, b) if row]
                expected = BIAS ** len(factors) * phase(labels & sum(1 << k for k in factors))
            assert final.moment(sites) == expected
            comparisons += 1
    assert uphill > 0
    return bayes, flips, uphill, comparisons


def local_draws(rows, labels, rng):
    prefix = LocalGibbsPrefix(rows[:-1], labels & ((1 << 60) - 1), max(rows).bit_length(), 5)
    histories = projections = 0
    for _ in range(80):
        view = prefix.start_draw(rng)
        initial = rows[-1] & rows[0]
        bit = bool(view.read(initial))
        chosen = rows[1 if bit else 2]
        bits = [1 << j for j in range(chosen.bit_length()) if (chosen >> j) & 1]
        rng.shuffle(bits)
        windows = [initial, initial | sum(bits[:55]), initial | sum(bits[:56]), initial | chosen]
        previous = 0
        for window in windows:
            scopes = prefix.closing_rows(window)
            current = [(prefix.rows[j], (view.noisy >> j) & 1) for j in scopes]
            old = [(prefix.rows[j], (view.noisy >> j) & 1) for j in prefix.closing_rows(previous)]
            assert row_basis(current, keep=previous) == row_basis(old, keep=previous)
            value = view.read(window)
            assert view.read(previous) == value & previous
            previous = window
            projections += 1
        assert (value & chosen).bit_count() % 2 == ((view.noisy >> (1 if bit else 2)) & 1)
        histories += 1
    return histories, projections


def full_degree_control(rng):
    rows = [1 | (((1 << 59) - 1) << (1 + j * 59)) for j in range(128)]
    labels = rng.getrandbits(128)
    prefix = LocalGibbsPrefix(rows, labels, 1 + 128*59, 1024)
    for misses in range(129):
        mass = comb(128, misses) * 256 ** (128 - misses)
        reversed_mass = comb(128, 128-misses) * 256 ** misses
        ratio = WEIGHT ** (128 - 2*misses)
        assert mass * ratio == reversed_mass
        assert mass * ratio/(1+ratio) == reversed_mass/(1+ratio)
    for _ in range(48):
        subset = rng.getrandbits(128)
        assert prefix.moment(row_sum(rows, subset)) == phase(labels & subset) * BIAS ** subset.bit_count()
    return 129, 48


def closure_cascades(rng):
    # Each row after the first borrows the last two names of its predecessor.
    rows = [((1 << 60) - 1) << (58*j) for j in reversed(range(6))]
    prefix = LocalGibbsPrefix(rows, 41, 350, 20)
    private = [row & ~union_of_sites(other for other in rows if other != row) for row in rows]
    cascade = 0
    for j, mask in enumerate(private):
        needed = 56 if j == 5 else 54
        for _ in range(needed):
            bit = mask & -mask
            cascade |= bit
            mask ^= bit
    assert set(prefix.closing_rows(cascade)) == set(range(6))
    compared = 0
    for _ in range(150):
        window = rng.getrandbits(350) | row_sum(rows, rng.getrandbits(6))
        active = sum(1 << j for j in prefix.closing_rows(window))
        for subset in range(64):
            boundary = row_sum(rows, subset)
            if boundary & ~window == 0:
                assert subset & ~active == 0
                assert prefix.moment(boundary) == phase(41 & subset) * BIAS ** subset.bit_count()
                compared += 1
    return compared


def union_of_sites(masks):
    result = 0
    for mask in masks:
        result |= mask
    return result


def global_error_fibers(rng):
    cosets = canonical_atoms = edits = 0
    for n in range(2, 7):
        for _ in range(8):
            m = n + 3
            rows = [rng.randrange(1, 1 << n) for j in range(m)]
            h = rng.getrandbits(m)
            counts = {}
            for x in range(1 << n):
                errors = sum(((((x & row).bit_count() ^ (h >> j)) & 1) << j)
                             for j, row in enumerate(rows))
                counts[errors] = counts.get(errors, 0) + 1
            rank = len(counts).bit_length()-1
            assert set(counts.values()) == {1 << (n-rank)}
            product_mass = [256 ** (m-e.bit_count()) for e in range(1 << m)]
            mass = sum(product_mass[e] for e in counts)
            pivot_bound = (F(256, 257) ** (m-rank)) * 257**m
            assert mass <= pivot_bound
            spin_total = sum(count * product_mass[e] for e, count in counts.items())
            for e, count in counts.items():
                assert F(count * product_mass[e], spin_total) == F(product_mass[e], mass)
                canonical_atoms += 1
            neighborhood = set(counts)
            for j in range(m):
                translate = {e ^ (1 << j) for e in counts}
                assert sum(product_mass[e] for e in translate) <= pivot_bound
                neighborhood.update(translate)
                edits += 1
            assert sum(product_mass[e] for e in neighborhood) <= (m+1)*pivot_bound
            cosets += 1
    assert 1-1/(F(9999, 10000)*F(26, 25)) > F(19, 500)
    assert F(19, 500*257) - F(13, 100000) > F(1, 60000)
    # e^12 > 100000 follows already from this partial Taylor sum.
    assert sum(F(12**j, factorial(j)) for j in range(16)) > 100000
    return cosets, canonical_atoms, edits


def heterogeneous_temperatures():
    weights = [F(1), WEIGHT, F(7, 8), F(3, 5), F(9, 8), F(2)]
    means = [(1-w)/(1+w) for w in weights]
    probabilities = [prod(w**((e >> j) & 1)/(1+w) for j, w in enumerate(weights))
                     for e in range(1 << len(weights))]
    comparisons = 0
    for labels in (0, 37, 63):
        for word in range(1 << len(weights)):
            signs = [phase((e ^ labels) & word) for e in range(len(probabilities))]
            mean = sum(p * sign for p, sign in zip(probabilities, signs))
            assert mean == phase(labels & word)*prod(m for j, m in enumerate(means) if word & (1 << j))
            for j, w in enumerate(weights):
                cross = sum(p * sign for e, (p, sign) in enumerate(zip(probabilities, signs))
                            if e & (1 << j))
                rest = prod(m for i, m in enumerate(means) if i != j and word & (1 << i))
                derivative = -2*w/(1+w)**2 * phase(labels & word) * rest if word & (1 << j) else 0
                assert derivative == cross - mean*w/(1+w)
                comparisons += 1
    return comparisons


def received_complete_cut(decorated, rng):
    raw = complete_stars(61)
    clauses = []
    for i, row in enumerate(raw):
        sites = [62+j for j in range(row.bit_length()) if row & (1 << j)]
        if decorated and i == 0:
            sites[0] *= -1
        for j in range(30):
            pivot = (i+1) if j < 15 else -(i+1)
            clauses.append((pivot, sites[2*j], sites[2*j+1]))
    _, _, blocks = print_native(clauses, decorated)
    hidden, _ = transformed([row for block in blocks for row in block], rng)
    source, kind, _ = recover_printed_junctions(hidden)
    assert kind == decorated
    checks = SignedFourChecks(source)
    positions = {v: j for j, v in enumerate(checks.sites)}
    rows = [sum(1 << positions[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    labels = odd_target(checks.model.rows, checks.pivots)
    assert (labels.bit_count() % 2) == int(not decorated)
    return len(hidden), rows, labels


def physical_cut(decorated, rng):
    row_count, rows, labels = received_complete_cut(decorated, rng)
    results = full_face_checks(rows, labels, rng)
    histories = local_draws(rows, labels, rng)
    true = phase(labels & (1 << 60)) * cut_expectation(rows, 60, labels, rows[-1])
    assert true == phase(labels) * BIAS ** 60 and abs(true)/2 > F(3128, 10000)
    return row_count, results, histories, float(true)


if __name__ == "__main__":
    random = Random(256128)
    print("Literal Fourier coefficients, block updates and reconstructed Gibbs atoms", literal_equilibrium())
    print("Occurrence-128 flip levels and named moment controls", full_degree_control(random))
    print("Error cosets, exact conditioned atoms and single-edit translates", global_error_fibers(random))
    print("Heterogeneous temperature derivatives including the uniform point", heterogeneous_temperatures())
    print("Represented displacements inside cascading windows", closure_cascades(Random(56128)))
    for decoration in (False, True):
        print("Shuffled rows, Bayes/flip/nonzero-odd/Gram checks, adaptive reads and true signed mean",
              physical_cut(decoration, random), flush=True)
