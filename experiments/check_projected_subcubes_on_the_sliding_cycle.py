"""Literal, spectral, marked-transfer and fugacity controls for the raw sliding-cycle law."""

from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, product
from math import comb, prod
from random import Random

from check_unate_sites_in_the_full_native_law import literal_table
from check_winding_at_signed_five_row_junctions import conditional_atom
from parity_scores_at_five_row_junctions import COLD
from projected_subcubes_on_the_sliding_cycle import ProjectedSubcubeCycle, ball_size, center_kernel


def literal_heights(model):
    return [sum(comb(j, k)*model.coefficients[k] for k in range(j+1)) for j in range(4)]


def local_fugacity_certificate(heights, floor):
    """Each conditional center numerator divided by z dominates floor times its denominator."""
    count = 0
    for border in product((0, 1), repeat=4):
        numerator, denominator = [0]*6, [0]*6
        for center in product((0, 1), repeat=5):
            word = border[:2]+center+border[2:]
            zeros = center.count(0)
            weight = prod(heights[sum(word[i:i+3])] for i in range(7))
            denominator[zeros] += weight
            if not center[2]:
                numerator[zeros-1] += weight
        for left, right in zip(accumulate(numerator), accumulate(denominator)):
            assert left*floor.denominator > right*floor.numerator
            count += 1
    return count


def raw_weights(n, heights):
    return [prod(heights[sum((word >> ((i+j) % n)) & 1 for j in range(3))]
                 for i in range(n)) for word in range(1 << n)]


def pin_union_weights(weights):
    """Recover all all-one subcube coefficients independently by Boolean inversion."""
    masses = weights.copy()
    for i in range((len(weights)-1).bit_length()):
        for word in range(len(weights)):
            if (word >> i) & 1:
                masses[word] -= masses[word ^ (1 << i)]
    assert min(masses) > 0
    return masses


def enumerated_marks(model):
    masses = Counter()
    for marks in product(range(8), repeat=model.n):
        pins = sum(1 << i for i in range(model.n)
                   if any((marks[(i-j) % model.n] >> j) & 1 for j in range(3)))
        masses[pins] += prod(model.coefficients[s.bit_count()] for s in marks)
    return list(map(masses.__getitem__, range(1 << model.n)))


def walsh_controls():
    checks = 0
    for m in range(10):
        for d in range(m+1):
            total = 0
            for h in range(m+1):
                difference = (1 << h)-1
                direct = sum((-1)**((difference & s).bit_count())
                             for s in range(1 << m) if s.bit_count() <= d)
                assert center_kernel(m, d, h) == direct
                total += comb(m, h)*direct**2
                checks += 1
            assert total == (1 << m)*ball_size(m, d)
            assert F(center_kernel(m, d, 0)**2, total) == F(ball_size(m, d), 1 << m)
    return checks


def word_controls(n, decorated):
    degree = n//2-1
    model = ProjectedSubcubeCycle(n, degree, decorated)
    heights = literal_heights(model)
    a = F(heights[2], heights[3])**3
    weights = raw_weights(n, heights)
    unions = pin_union_weights(weights)
    if n <= 4:
        assert enumerated_marks(model) == unions
    assert sum(weights) == model.partition
    pin_pgf = Counter()
    for pins, weight in enumerate(unions):
        m = pins.bit_count()
        pin_pgf[m] += weight << (n-m)
    for z in (F(0), F(1, 7), F(1, 2), F(7, 8), F(1)):
        y = 2/(1+z)
        assert sum(w*y**m for m, w in pin_pgf.items()) == y**n*sum(
            w*z**(n-x.bit_count()) for x, w in enumerate(weights))
    total, cost = F(0), F(0)
    for x in range(1 << n):
        hist = Counter()
        compatible_mass = free_sum = 0
        for pins, w in enumerate(unions):
            m, h = pins.bit_count(), (pins & ~x).bit_count()
            hist[m, h] += w
            if h == 0:
                compatible_mass += w
                free_sum += (n-m)*w
        assert hist == model.pin_histogram(x)
        assert compatible_mass == weights[x] and free_sum >= n*a*weights[x]
        if x == (1 << n)-1:
            assert free_sum == n*a*weights[x]
        # Score all words, including those with a failed source triple.
        pi = F(weights[x], model.partition)
        q = model.raw_atom(x)
        retained = sum(F(w*ball_size(m, degree), 1 << m)
                       for (m, h), w in hist.items() if h == 0)/model.partition
        assert q >= retained > 0
        if x == (1 << n)-1:
            assert q == retained
        if n <= 5:
            cost += pi*pi/q
        total += q
    assert total == 1
    if n <= 5:
        bound = sum(F(w << m, ball_size(m, degree)) for m, w in pin_pgf.items())/model.partition
        assert 1 <= cost <= bound
    return 1 << n


def native_controls(decorated, rng):
    checked = draws = 0
    for n, degree in ((4, 0), (5, 2), (7, 3), (9, 9)):
        model = ProjectedSubcubeCycle(n, degree, decorated)
        heights = literal_heights(model)
        for _ in range(3):
            full = model.draw_native(rng)
            source = {i+1: full[i+1] for i in range(n)}
            raw = sum(b << (i-1) for i, b in source.items())
            energy = conditional_atom(model.rows, source, full, decorated, COLD)
            truth = [sum(source[v] for v in row) for row in model.rows]
            expected = COLD**energy/((1 << (n+1))*prod(model.heights[j] for j in truth))
            q = model.raw_atom(raw)
            assert model.native_atom(full) == q*expected
            if degree == 0:
                assert q == F(1, 1 << n)
            if degree == n:
                assert q == F(prod(heights[j] for j in truth), model.partition)
            draws += 1
            checked += (19+6*decorated)*n
    return draws, checked


def main():
    rng = Random(79523)
    walsh = walsh_controls()
    micro = words = conditions = draws = rows = 0
    for decorated, floor, d in ((False, F(816, 10000), F(419, 1000)),
                                (True, F(497, 10000), F(451, 1000))):
        model = ProjectedSubcubeCycle(4, 1, decorated)
        heights = literal_heights(model)
        exact, atoms = literal_table(decorated)
        assert all(x*exact[3] == y*heights[3] for x, y in zip(heights, exact))
        a = F(heights[2], heights[3])**3
        assert 0 < a < F(1, 5) and F(1, 2)-floor < d < (1-a)/2
        print('decorated', decorated, 'uniform threshold', float((1-a)/2),
              'full-moment sufficient fraction', float(F(1, 2)-floor))
        micro += atoms
        conditions += local_fugacity_certificate(heights, floor)
        words += sum(word_controls(n, decorated) for n in (3, 4, 5, 6))
        new_draws, new_rows = native_controls(decorated, rng)
        draws += new_draws
        rows += new_rows
    print('literal packet words', micro, 'Walsh kernels', walsh, 'raw atom scores', words,
          'fugacity inequalities', conditions, 'full native draws', draws, 'printed rows', rows)


if __name__ == '__main__':
    main()
