"""Literal cycle characters, hidden cut orbits, same-color triples and random projection bounds."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

from quantum_access_to_warm_loss_records import derivative_matrix, literal_reduction, row_images
from scalar_loss_samples_with_local_pins import coordinate_masks, histogram, loss_masks
from uniform_xor_packet_failures import literal_failures
from warm_records_on_one_variable_color import ColorCycleDecoder


def cactus(cells):
    """A chain of four-cycles with distinct first-color labels paired across adjacent cells."""
    a_count = 2*cells
    rows = []
    for i in range(cells):
        for lane in (0, 1):
            right = a_count+cells+1+2*i+lane
            rows.append((2*i+lane, a_count+i, right))
            rows.append((2*((i-1) % cells)+lane, a_count+i+1, right))
    return tuple(rows)


def projection_bounds():
    for side in (4, 8, 16, 32, 64):
        for t in range(1, side//2+1):
            l = 5*t//4
            assert comb(side, t)*comb(side, l)*F(l, side)**(24*t) < F(1, 500)**t
    # Uniform base at t/side=1/2, using e < 3.
    assert 3**9*F(5, 4)**96*500**4 < 2**87
    return 62


def exact_native():
    cells = 3
    rows = cactus(cells)
    n = 5*cells+1
    d = ColorCycleDecoder(rows)
    ymask = (1 << (2*cells))-1
    image = row_images(n, rows)
    equations = set(image)
    hidden_cuts = set(image[::1 << (2*cells)])
    assert len(equations) == (1 << (len(rows)-1)) and len(hidden_cuts) == 1 << (3*cells)
    assert all(q.rows.bit_count() == q.first_sites.bit_count() == 4 for q in d.queries)
    for sign in range(1 << len(rows)):
        rhs = [(sign & query.rows).bit_count() % 2 for query in d.queries]
        normalized = d.representative(rhs)
        assert (sign ^ normalized) in hidden_cuts
        visible = d.extendible_first_word(normalized)
        assert (visible is not None) == (sign in equations)
        if visible is not None:
            assert visible & ~ymask == 0 and (sign ^ image[visible]) in hidden_cuts

    maximum = len(rows)
    integer_weight = [7**v*8**(maximum-v) for v in range(maximum+1)]
    tau = F(1, 15)
    direct, moment_checks, decoded, marginals = 0, 0, 0, 0
    for sector in range(1 << cells):
        sign = d.representative(tuple((sector >> i) & 1 for i in range(cells)))
        law = Counter(((w ^ sign).bit_count(), x & ymask) for x, w in enumerate(image))
        by_word = Counter()
        by_loss = Counter()
        for (v, y), count in law.items():
            by_word[y] += count*integer_weight[v]
            by_loss[v] += count
        total = sum(by_word.values())
        expectations = {}
        for query in d.queries:
            value = F(sum((-1)**((a & query.first_sites).bit_count() % 2)*n for a, n in by_word.items()), total)
            relation_sign = (-1)**sign.bit_count()
            exact = ((-1)**(query.rows & sign).bit_count()
                     * (tau**4+relation_sign*tau**(maximum-4))/(1+relation_sign*tau**maximum))
            assert value == exact
            expectations[query.first_sites] = value
            moment_checks += 1

        def counted(mask, trials):
            # Round the exact warm expected count to a single integer batch for the decoder.
            ones = (1-expectations[mask])*trials/2
            return (2*ones.numerator+ones.denominator)//(2*ones.denominator)

        normalized, visible = d.learn(counted, 12)
        assert normalized == sign and (visible is not None) == (sign in equations)
        decoded += 1
        for selected in combinations(range(2*cells), 3):
            mask = sum(1 << i for i in selected)
            marginal = Counter()
            for (v, y), count in law.items():
                marginal[v, y & mask] += count
            assert all(count*8 == by_loss[v] for (v, _), count in marginal.items())
            assert len(marginal) == 8*len(by_loss)
            marginals += len(marginal)
        if sector in (0, 1):
            scopes = [tuple(g+1 for g in row) for row in rows]
            flags = literal_failures(scopes, sign, n)
            columns, full = coordinate_masks(n)
            literal_hist = histogram(loss_masks(rows, sign, columns, full), full)
            assert [by_loss[i] for i in range(maximum+1)] == literal_hist
            for x in (0, 1, 528, 8227, 64521):
                assert sum(((f >> x) & 1) << i for i, f in enumerate(flags)) == image[x] ^ sign
            direct += len(rows)*4
    return len(equations)*2, moment_checks, decoded, marginals, direct


def coherent_triples():
    core = cactus(3)
    rows = core+((0, 16, 17),)
    image = row_images(18, rows)
    amplitudes = [15**y.bit_count()*16**(len(rows)-y.bit_count()) for y in range(1 << len(rows))]
    selected = (0, 2, 4)
    hidden_shift = image[1 << 6]
    coefficients = 0
    for sign in (0, 1):
        native = literal_reduction(image, sign, selected, amplitudes, int.bit_count)
        assert native == derivative_matrix(image, sign, selected, amplitudes)
        assert native == literal_reduction(image, sign ^ hidden_shift, selected, amplitudes, int.bit_count)
        assert sum(value for (a, b), value in native.items() if a == b) == 1
        coefficients += len(native)
    return coefficients


def exceptional_rows():
    d = ColorCycleDecoder(cactus(9))
    rows = d.rows
    # The binary cycle space of the unmeasured colors has exactly one basis square per cell.
    cases = 0
    for h in range(1 << 9):
        cycle = boundary = 0
        for i, q in enumerate(d.queries):
            if h >> i & 1:
                cycle ^= q.rows
                boundary ^= q.first_sites
        explicit = 0
        for j, row in enumerate(rows):
            if cycle >> j & 1:
                for v in row:
                    explicit ^= 1 << v
        assert explicit == boundary and boundary.bit_count() % 2 == 0
        assert cycle.bit_count() == 4*h.bit_count()
        if 0 < boundary.bit_count() <= 3:
            raise AssertionError("a same-color triple supported a nonconstant cycle character")
        cases += 1
    # Parallel public edges give a two-edge cycle with repeated first labels canceled by XOR.
    parallel = ColorCycleDecoder(((0, 2, 3), (0, 2, 3), (1, 2, 3)))
    assert [(q.rows.bit_count(), q.first_sites) for q in parallel.queries] == [(2, 0), (2, 3)]
    return cases, 2


if __name__ == "__main__":
    print("Exact projected-graph expansion bounds", projection_bounds(), flush=True)
    print("All hidden signings, literal cycle moments, decoded sectors, three-site bins and CNF rows",
          exact_native(), flush=True)
    print("Exact coherent triple entries, including hidden-cut translations", coherent_triples(), flush=True)
    print("Complete projected four-cycle combinations and parallel edges", exceptional_rows(), flush=True)
