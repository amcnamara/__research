"""Exact controls for visible exchanges and repeated words in hidden fibers."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import prod
from random import Random

from complementary_minors_after_summing_private_sites import BINARY
from product_weights_on_repeated_terminal_witnesses import nonsingular_minor
from tagged_terminal_parity import rank


def symmetric_rows(n, entries):
    rows = [0] * n
    for i, j in entries:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return rows


def cut_rank(rows, visible):
    return rank(row >> visible for row in rows[:visible])


def anchor(support, n, word):
    """Recover the symmetric chart from independent one- and two-site tests."""
    diagonal = [support[word ^ (1 << i)] for i in range(n)]
    entries = [(i, i) for i in range(n) if diagonal[i]]
    for i, j in combinations(range(n), 2):
        if support[word ^ (1 << i) ^ (1 << j)] ^ (diagonal[i] & diagonal[j]):
            entries.append((i, j))
    return symmetric_rows(n, entries)


def boolean_degree(values):
    coefficients = values.copy()
    for i in range(len(values).bit_length() - 1):
        for mask in range(len(values)):
            if mask & (1 << i):
                coefficients[mask] ^= coefficients[mask ^ (1 << i)]
    return max((mask.bit_count() for mask, value in enumerate(coefficients) if value),
               default=-1)


def check_exchange_table(rows, support, visible):
    full = len(support) - 1
    crossing = cut_rank(rows, visible)
    swaps = [support[s] * support[full ^ s] for s in range(1 << visible)]
    assert boolean_degree(swaps) <= (visible + crossing) // 2
    if support[full]:
        assert sum(swaps) >= 1 << ((visible - crossing + 1) // 2)


def check_laws(rows, support, visible):
    """Compare all visible pairs using exact maxima over distinct hidden fibers."""
    crossing = cut_rank(rows, visible)
    words = range(1 << visible)
    hidden = len(rows) - visible
    weights = [prod(i + 2 if word >> i & 1 else 2 * visible + 3 - i
                    for i in range(visible)) for word in words]
    maxima = [Fraction(0) for _ in words]
    product_mass = [0 for _ in words]
    coupled_mass = [0 for _ in words]
    moment_checks = 0
    for h in range(1 << hidden):
        mass = [w * support[(h << visible) | word] for word, w in enumerate(weights)]
        total = sum(mass)
        if not total:
            continue
        activity = prod(i + 3 for i in range(hidden) if h >> i & 1)
        joint = 1 + h.bit_count() ** 2 if h.bit_count() % 2 == 0 else 0
        for word in words:
            maxima[word] = max(maxima[word], Fraction(mass[word], total))
            product_mass[word] += activity * mass[word]
            coupled_mass[word] += joint * mass[word]
        for copies in range(4, visible + 1, 2):
            if visible % copies:
                continue
            block = (1 << copies) - 1
            k = visible // copies
            code = [sum(block << (copies * i) for i in range(k) if x >> i & 1)
                    for x in range(1 << k)]
            moment = sum(
                mass[first] * mass[second] * 2 ** ((copies // 2 - 1) * (x ^ y).bit_count())
                for x, first in enumerate(code) for y, second in enumerate(code)
            )
            assert moment <= total ** 2
            moment_checks += 1
    totals = (sum(product_mass), sum(coupled_mass))
    assert all(totals)
    for w, y in combinations(words, 2):
        excess = max(0, (w ^ y).bit_count() - crossing)
        scale = 4 ** ((excess + 1) // 2)
        assert scale * maxima[w] * maxima[y] <= 1
        for marginal, total in zip((product_mass, coupled_mass), totals):
            assert scale * marginal[w] * marginal[y] <= total ** 2
    return len(words) * (len(words) - 1) // 2, moment_checks


def check_matrix(rows, splits, all_charts=False):
    n = len(rows)
    support = [nonsingular_minor(rows, s) for s in range(1 << n)]
    pairs = moments = 0
    if all_charts:
        for word, feasible in enumerate(support):
            if feasible:
                chart = anchor(support, n, word)
                assert all(nonsingular_minor(chart, s) == support[word ^ s]
                           for s in range(1 << n))
                assert all(cut_rank(rows, v) == cut_rank(chart, v) for v in splits)
    for visible in splits:
        check_exchange_table(rows, support, visible)
        p, m = check_laws(rows, support, visible)
        pairs += p
        moments += m
    return pairs, moments


def matrix_controls():
    matrices = pairs = moments = 0
    for n in range(1, 5):
        positions = list(combinations_with_replacement(range(n), 2))
        for mask in range(1 << len(positions)):
            rows = symmetric_rows(n, (edge for i, edge in enumerate(positions) if mask >> i & 1))
            p, m = check_matrix(rows, range(1, n + 1), all_charts=True)
            matrices += 1
            pairs += p
            moments += m
    exhaustive = matrices
    # The known nonstable support and larger, reproducible cuts, including two
    # four-copy blocks in the same interacting terminal law.
    rng = Random(240711)
    larger = [(BINARY, range(1, 8))]
    for _ in range(16):
        edges = (e for e in combinations_with_replacement(range(10), 2) if rng.getrandbits(1))
        larger.append((symmetric_rows(10, edges), (4, 8)))
    for rows, splits in larger:
        p, m = check_matrix(rows, splits)
        matrices += 1
        pairs += p
        moments += m
    return exhaustive, matrices - exhaustive, pairs, moments


def sharp_controls():
    cases = 0
    for d in range(1, 9):
        for r in range(d + 1):
            edges = [(i, d + i) for i in range(r)]
            edges.extend((i, i + 1) for i in range(r, d - 1, 2))
            if (d - r) % 2:
                edges.append((d - 1, d - 1))
            rows = symmetric_rows(d + r, edges)
            full = (1 << (d + r)) - 1
            swaps = [nonsingular_minor(rows, s) * nonsingular_minor(rows, full ^ s)
                     for s in range(1 << d)]
            assert cut_rank(rows, d) == r
            assert boolean_degree(swaps) == (d + r) // 2
            assert sum(swaps) == 1 << ((d - r + 1) // 2)
            cases += 1
    return cases


def hidden_copy_control():
    copies = 4
    rows = symmetric_rows(2 * copies, ((i, copies + i) for i in range(copies)))
    masks = range(1 << copies)
    endpoints = (0, len(masks) - 1)
    product_mass = [0 for _ in masks]
    coupled_mass = [0 for _ in masks]
    for h in masks:
        for w in masks:
            feasible = nonsingular_minor(rows, (h << copies) | w)
            assert feasible == (w == h)
            product_mass[w] += feasible
            coupled_mass[w] += feasible * (h in endpoints)
    moments = []
    for mass in (product_mass, coupled_mass):
        moments.append(sum(Fraction(sum(mass), 4 * mass[x]) for x in endpoints))
    assert moments == [8, 1]
    return moments


def physical_copy_control(k=8, unmirrored=2):
    # Each unmirrored block consists of twelve independent visible equality
    # pairs. Compute the endpoint weights and the total from the local minors.
    pair = symmetric_rows(2, [(0, 1)])
    table = [nonsingular_minor(pair, s) for s in range(4)]
    endpoints = [Fraction(table[s], sum(table)) ** 12 for s in (0, 3)]
    mirrors = symmetric_rows(48, ((i, i + 24) for i in range(24)))
    crossing = (k - unmirrored) * cut_rank(mirrors, 24)
    clean_mass = Fraction(1, 2 ** k)
    moment = 0
    for x in range(1 << k):
        # The coupled hidden law gives each mirrored logical phase mass 1/2.
        proposal = Fraction(1, 2 ** (k - unmirrored))
        for i in range(unmirrored):
            proposal *= endpoints[x >> i & 1]
        moment += clean_mass ** 2 / proposal
    assert crossing == 24 * (k - unmirrored)
    assert moment == 2 ** (11 * unmirrored)
    return crossing, moment


def physical_constants():
    nu, rho = Fraction(1, 400), Fraction(1, 8192)
    rank_deficit = Fraction(1, 100)
    # H_2(2^-13) <= (13 + log_2 e) 2^-13 < 15/8192.
    assert (rank_deficit - 2 * nu) / 24 == Fraction(1, 4800)
    assert min(nu - 15 * rho, 11 * rho / 2) > Fraction(1, 2048)
    assert Fraction(6624, 2 ** 95) < Fraction(1, 4096)


if __name__ == "__main__":
    print("Exhaustive matrices, additional matrices, endpoint pairs, fiber moments:",
          *matrix_controls())
    print("Sharp fixed-completion cases:", sharp_controls())
    print("Clean second moments for product and coupled hidden copy weights:", *hidden_copy_control())
    print("Eight 24-copy differences, two unmirrored, cut rank and clean second moment:",
          *physical_copy_control())
    physical_constants()
    print("Rank 23.99k: exact entropy and bridge margins verified.")
