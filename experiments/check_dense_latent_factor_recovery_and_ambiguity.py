"""Test the interaction rank, the Mermin-cell optimum and a missing cross-factor comparison."""

from collections import Counter
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_tensor_products_of_small_pauli_line_tests import packed
from check_unconditioned_three_occurrence_native_sources import transformed
from dense_pauli_sites_with_two_contextual_factors_per_row import cell_contexts, growing_stars
from reconstructing_pauli_factors_from_received_row_planes import canonical_span, read_native_word, read_star_word, wedge
from rounding_named_pauli_clause_measurements import lines, ordinary_loss, symplectic


def interaction_rank():
    reports = []
    for r in (4, 6, 8, 12, 16):
        rng = Random(905113+r)
        basis = {}
        target = 4*r*(4*r-1)//2-r
        for cells in range(1, target+1):
            for a, b, _ in cell_contexts(r, rng):
                direction = wedge(packed(a, 2), packed(b, 2), 4*r)
                while direction:
                    k = direction.bit_length()-1
                    if k not in basis:
                        basis[k] = direction
                        break
                    direction ^= basis[k]
            if len(basis) == target:
                break
        assert len(basis) == target
        reports.append((r, cells, target))
    return reports


def ambiguous_planes():
    space = [tuple(1 << i for i in range(4)), tuple(1 << (4+i) for i in range(4))]
    systems = {tuple(space)}
    data = [(a << k, b << k, c << k) for a, b, c, _ in lines(2) for k in (0, 4)]
    assert len(canonical_span(wedge(a, b, 8) for a, b, _ in data)) == 10
    for x, y in product(range(1, 16), repeat=2):
        def move(t):
            mask = x | (y << 4)
            flip = symplectic(x, t & 15, 2) ^ symplectic(y, t >> 4, 2)
            return t ^ (mask if flip else 0)
        parts = tuple(canonical_span(move(v) for v in block) for block in space)
        systems.add(parts)
        for a, b, c in data:
            u, v, w = map(move, (a, b, c))
            assert u ^ v == w
            active = 0
            for j in (0, 4):
                left, right = (u >> j) & 15, (v >> j) & 15
                assert not symplectic(left, right, 2)
                active += bool(left and right and left != right)
            assert active == 1
    assert len(systems) == 226
    return len(systems), 225*len(data)


def optimum_controls(printer):
    histogram = Counter()
    for sites, (start, end) in zip(printer.primary, printer.cells):
        best = 24
        for mask in range(64):
            word = {v: (mask >> j) & 1 for j, v in enumerate(sites)}
            loss = 0
            for i in range(start, end, 30):
                critical = [0, 0]
                for p, a, b in printer.rows[i:i+2]:
                    if word[abs(a)] == (a < 0) and word[abs(b)] == (b < 0):
                        critical[int(p < 0)] += 1
                loss += min(critical)
            histogram[loss] += 1
            best = min(best, loss)
        assert best == 1
    assert set(histogram) == {1, 3}
    return sorted(histogram.items())


def genuine_words():
    reports = []
    for r, n, seed in ((4, 24, 10), (6, 55, 3)):
        printer = growing_stars(r, n, seed)
        rows = printer.rows
        assert len(rows) == 750*n-30
        degrees = Counter(abs(v) for row in rows for v in row)
        assert max(degrees.values()) == 30
        weight = min(sum(x != 0 for x in d) for d in printer.digits.values())
        assert weight >= 2
        ambient = printer.disguised_directions(Random(671+r))
        old, gauge = transformed(rows, Random(157030+r))
        projected = {abs(gauge[v]): a << 3 for v, a in ambient.items()}
        word, k, ranks = read_star_word(old, projected)
        assert k == r and ranks == (4*r, r, r)
        loss = ordinary_loss(old, word)
        assert n <= loss and 25*loss <= 2*len(rows)
        optima = optimum_controls(printer)
        native = []
        if r == 4:
            for decorated in (False, True):
                _, _, blocks = print_native(rows, decorated)
                raw, names = transformed([e for block in blocks for e in block], Random(7444+decorated))
                del blocks
                axes = {abs(names[v]): a for v, a in ambient.items()}
                physical, k, dim = read_native_word(raw, axes)
                price = ordinary_loss(raw, physical)
                assert k == r and dim == ranks and n <= price and 25*price <= 2*len(rows)
                native.append((len(raw), price))
                del physical, raw
        reports.append((r, n, len(rows), weight, loss, optima, native))
    return reports


if __name__ == "__main__":
    print("Factors, independent cells and observed bivector rank", interaction_rank())
    print("Indistinguishable decompositions and individual transformed lines", ambiguous_planes())
    print("Complete connected words, exact cell optima and physical scores", genuine_words())
