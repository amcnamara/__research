"""Conditional interpolation odds for repeated inactive rows in two actual balanced stars."""

from collections import Counter
from fractions import Fraction
from itertools import product

from conditional_implication_moments import solve_gf2
from interpolating_opposite_row_differences_on_the_near_odd_source import CrossRowSampler


def balanced_sampler(noise):
    """Share the thirty exterior pairs across pivots, with independent inactive-row labels."""
    plant = {v: int(v % 3 == 0) for v in range(3, 63)}
    plant.update({1: 0, 2: 0})
    rows = []
    for pivot in (1, 2):
        for slot in range(30):
            inactive = int(slot >= 15)
            a, b = 3+2*slot, 4+2*slot
            bad = ((noise >> (2*(pivot-1)+slot-15)) & 1) if slot in (15, 16) else 0
            sign_a = (slot+pivot) % 2
            sign_b = 1 ^ inactive ^ plant[a] ^ plant[b] ^ sign_a ^ bad
            row = (-pivot if inactive else pivot, -a if sign_a else a, -b if sign_b else b)
            values = [plant[abs(v)] ^ (v < 0) for v in row]
            assert any(values) and sum(values) % 2 == 1 ^ bad
            rows.append(row)
    sampler = CrossRowSampler(rows, {1, 2})
    planted = sum(plant[v] << i for i, v in enumerate(sampler.names))
    return sampler, planted


def projected_dual(exterior, inactive):
    """Return B^T ker X^T and the size of ker X^T before projection."""
    projected = set()
    kernel_size = 0
    for mask in range(1 << len(exterior)):
        old = labels = 0
        for j, (x, label) in enumerate(zip(exterior, inactive)):
            if (mask >> j) & 1:
                old ^= x
                labels ^= 1 << label
        if old == 0:
            projected.add(labels)
            kernel_size += 1
    assert kernel_size % len(projected) == 0
    return projected, kernel_size


def audit():
    addresses = [225*p + 15*a + j for p, a, j in product(range(2), repeat=3)]
    labels = [2*p+j for p, _, j in product(range(2), repeat=3)]
    observed = []
    for noise in range(16):
        sampler, planted = balanced_sampler(noise)
        equations = [sampler.equation(address) for address in addresses]
        assert all(((x & planted).bit_count() % 2) ^ rhs == ((noise >> label) & 1)
                   for (x, rhs), label in zip(equations, labels))
        observed.append(equations)

    # The sampled equations use four disjoint exterior pairs. Vary one site
    # of each from its planted value to realize all possible exterior responses.
    varying = [sampler.names.index(3+2*j) for j in (0, 1, 15, 16)]
    candidate_words = [planted ^ sum(1 << v for j, v in enumerate(varying) if (i >> j) & 1)
                       for i in range(16)]
    beta = Fraction(1, 8)
    weights = [beta**w.bit_count()*(1-beta)**(4-w.bit_count()) for w in range(16)]
    odds = Counter()
    ranks = Counter()
    repeated_projection = 0
    representatives = {}
    for sample in product(range(8), repeat=4):
        exterior = [observed[0][i][0] for i in sample]
        inactive = [labels[i] for i in sample]
        dual, kernel_size = projected_dual(exterior, inactive)
        repeated_projection += kernel_size > len(dual)
        probability = sum((1-2*beta)**a.bit_count() for a in dual) / len(dual)
        allowed = {tuple((x & word).bit_count() % 2 for x in exterior) for word in candidate_words}
        direct = Fraction()
        feasible_noise = set()
        for noise, (noisy, weight) in enumerate(zip(observed, weights)):
            literal = [noisy[i] for i in sample]
            valid = tuple(rhs for _, rhs in literal) in allowed
            assert (solve_gf2(literal) is not None) == valid
            if valid:
                direct += weight
                feasible_noise.add(noise)
        assert direct == probability
        d = len(dual).bit_length()-1
        assert len(dual) == 1 << d and Fraction(1, 2**d) <= direct <= (1-beta)**d
        ranks[d] += 1
        odds[probability] += 1
        key = frozenset(dual)
        if key in representatives:
            assert representatives[key][1] == feasible_noise
        else:
            representatives[key] = sample, feasible_noise, probability
    assert odds == {Fraction(1): 1592, Fraction(25, 32): 2312,
                    Fraction(337, 512): 96, Fraction(625, 1024): 96}
    assert ranks == {0: 1592, 1: 2408, 2: 96}
    overlap_example = None
    for left, right in product(representatives, repeat=2):
        seq1, valid1, p1 = representatives[left]
        seq2, valid2, p2 = representatives[right]
        # Feasible noise is shared across trials. Candidate exterior words
        # may vary between the trials, as in independently solving each system.
        joint = sum(weights[w] for w in valid1 & valid2)
        total = {v ^ w for v, w in product(left, right)}
        assert joint == sum((1-2*beta)**v.bit_count() for v in total)/len(total)
        overlaps = any(v & w for v, w in product(left, right))
        assert joint >= p1*p2 and (joint > p1*p2) == overlaps
        if overlaps and left & right == {0} and overlap_example is None:
            overlap_example = ([addresses[i] for i in seq1], [addresses[i] for i in seq2],
                               p1, p2, joint, joint-p1*p2)
    assert overlap_example is not None
    return dict(odds), dict(ranks), repeated_projection, len(representatives)**2, overlap_example


if __name__ == "__main__":
    print("conditional odds, dimensions, noninjective projections, two-trial pairs, overlap example",
          *audit())
