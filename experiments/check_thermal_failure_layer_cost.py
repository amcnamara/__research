"""Independent finite layer, retained-source, and literal five-row importance checks."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, prod, sqrt
from random import Random
from unittest.mock import patch

import thermal_failure_layer_cost as physical
from check_sat_loss_at_five_row_junctions import clause_weight, literal_masks, loss, print_native
from failure_layer_polynomial_kernels import layer_optima, radialized_kernel
from thermal_failure_layer_cost import clause_law, importance_comparison


def psd_nullity(matrix):
    """Certify positive semidefiniteness and return the nullity by exact elimination."""
    nullity = 0
    previous = 1
    while matrix:
        pivot, *row = matrix[0]
        assert pivot >= 0
        if pivot == 0:
            assert not any(row)
            matrix = [old[1:] for old in matrix[1:]]
            nullity += 1
            continue
        new_matrix = []
        for i, old in enumerate(matrix[1:]):
            new_row = []
            for j, value in enumerate(old[1:]):
                quotient, remainder = divmod(pivot*value-row[i]*row[j], previous)
                assert remainder == 0
                new_row.append(quotient)
            new_matrix.append(new_row)
        previous = pivot
        matrix = new_matrix
    return nullity


def check_labeled_optimum(n, d, k, hit):
    # For monomials indexed by A,B, their product requires all s=|A union B|
    # bits to fail. A configuration with j failures has integer weight 7^(n-j).
    masks = [bits for bits in range(1 << n) if bits.bit_count() <= d]
    entries = []
    for s in range(n+1):
        shell = comb(n-s, k-s)*7**(n-k) if s <= k else 0
        entries.append(hit.numerator*8**(n-s) - hit.denominator*shell)
    pencil = [[entries[(a | b).bit_count()] for a in masks] for b in masks]
    assert psd_nullity(pencil) >= 1


@cache
def explicit_projection(r, degree, target):
    """Project the shell evaluation functional using individual labeled basis words."""
    targets = [x for x in range(1 << r) if x.bit_count() == target]
    terms = []
    for mask in range(1 << r):
        if mask.bit_count() <= degree:
            total = sum((-7)**((x & mask).bit_count()) for x in targets)
            terms.append((Fraction(total, len(targets)*7**mask.bit_count()), mask))
    return tuple(sum(c*(-7)**((x & mask).bit_count()) for c, mask in terms)
                 for x in range(1 << r))


def explicit_kernel(n, d, k, h):
    values = explicit_projection(n-2*h, d-h, k-h)
    masses = [Fraction(0) for _ in range(n+1)]
    for x in range(1 << n):
        pair_factor = prod(((x >> (2*i)) & 1) - ((x >> (2*i+1)) & 1) for i in range(h))
        amplitude = pair_factor*values[x >> (2*h)]
        j = x.bit_count()
        masses[j] += 7**(n-j)*amplitude**2
    total = sum(masses)
    return tuple(value/total for value in masses)


def layer_controls():
    pencils = kernels = 0
    for n in range(1, 7):
        for d in range(n+1 if n < 6 else 4):
            results = layer_optima(n, d)
            assert len(results) == n+1
            for k, (hit, h) in enumerate(results):
                check_labeled_optimum(n, d, k, hit)
                pencils += 1
                assert 0 <= h <= min(k, n-k, d)
                for j in range(min(k, n-k, d)+1):
                    masses = explicit_kernel(n, d, k, j)
                    assert tuple(radialized_kernel(n,d,k,j)) == masses
                    assert masses[k] <= hit
                    if j == h:
                        assert masses[k] == hit
                    kernels += 1
    assert layer_optima(2,1)[1] == (1,1)
    assert explicit_kernel(2,1,1,0)[1] == Fraction(25,32)
    return pencils, kernels


def native_histograms(decorated):
    anchor, bits, blocks = print_native([(1,2,3)], decorated)
    masks = literal_masks(blocks[0])
    hist = [[Counter() for _ in range(8)] for _ in range(2)]
    for word in range(1 << bits):
        hist[(word >> (anchor-1)) & 1][word & 7][loss(masks,word)] += 1
    return hist, 1 << bits


def native_controls():
    literal_words = traces = retained_words = 0
    bases = []
    for decorated in (False,True):
        hist, words = native_histograms(decorated)
        literal_words += words
        for t in (Fraction(1,2), Fraction(1,1 << 256)):
            # With the common retained anchor fixed, sum every other native letter.
            weights = []
            for x in range(8):
                truth = tuple((x >> i) & 1 for i in range(3))
                native = [sum(count*t**v for v,count in by_source[x].items())
                          for by_source in hist]
                assert native[0] == native[1] == 2*clause_weight(truth,t,decorated)
                weights.append(native[0])
                traces += len(native)
            masses = tuple(w/sum(weights) for w in weights)
            q, a = clause_law(t, decorated)
            assert q == masses[0]
            assert a == 7*sum(w**2 for w in masses[1:])/(1-q)**2
            assert a > 1
            if t < Fraction(1,2):
                base = (float(q) + (1-float(q))*sqrt(float(a)))**2
                lo, hi = (1.59844,1.59845) if decorated else (1.43524,1.43525)
                assert lo < base < hi
                bases.append(base)
            for n in ((1,2,3) if t == Fraction(1,2) else (1,)):
                p = binomial(n,q)
                _, _, proposal = importance_comparison(n,1,q)
                raw_cost = filled_cost = Fraction(0)
                for word in product(range(8), repeat=n):
                    k = word.count(0)
                    atom = prod(masses[x] for x in word)
                    flags = proposal[k]/comb(n,k)
                    uniform = flags/7**(n-k)
                    filled = flags*atom/(q**k*(1-q)**(n-k))
                    raw_cost += atom**2/uniform
                    filled_cost += atom**2/filled
                    retained_words += 1
                assert filled_cost == sum(x*x/v for x,v in zip(p,proposal))
                assert raw_cost == sum(p[k]**2*a**(n-k)/proposal[k] for k in range(n+1))
                assert raw_cost > filled_cost
    return literal_words, traces, retained_words, bases


def binomial(n, q):
    return tuple(comb(n,k)*q**k*(1-q)**(n-k) for k in range(n+1))


class DrawRecord:
    """Record output-branch probabilities, including the unordered failure subset."""

    def __init__(self, seed):
        self.rng = Random(seed)
        self.weighted_index = physical.weighted_index
        self.probability = Fraction(1)

    def weighted(self, weights, rng):
        assert rng is self
        j = self.weighted_index(weights, self.rng)
        self.probability *= Fraction(weights[j], sum(weights))
        return j

    def randrange(self, *args):
        self.probability /= len(range(*args))
        return self.rng.randrange(*args)

    def sample(self, population, k):
        self.probability /= comb(len(population), k)
        return self.rng.sample(population, k)


def draw_controls():
    count = 0
    for n in (1, 3):
        rows = [(3*i+1, 3*i+2, 3*i+3) for i in range(n)]
        for decorated in (False,True):
            _, bits, blocks = print_native(rows,decorated)
            masks = literal_masks([row for block in blocks for row in block])
            for t in (Fraction(1,2), Fraction(1,1 << 256)):
                h = tuple(clause_weight(tuple((x >> i) & 1 for i in range(3)),t,decorated)
                          for x in range(8))
                z = 2*(2*sum(h))**n
                _, _, proposal = importance_comparison(n,1,Fraction(1,8))
                for retain in (False,True):
                    record = DrawRecord(4310+count)
                    with patch.object(physical, "weighted_index", record.weighted):
                        for _ in range(6):
                            record.probability = Fraction(1)
                            word = physical.draw_native(proposal,t,decorated,record,retain_source=retain)
                            assert 0 <= word < 1 << bits
                            truth = [(word >> (3*i)) & 7 for i in range(n)]
                            k = truth.count(0)
                            target = t**loss(masks,word)/z
                            source = prod(h[x]/sum(h) for x in truth)
                            conditional = (Fraction(1,7**(n-k)) if retain else
                                           prod(h[x]/sum(h[1:]) for x in truth if x))
                            expected = proposal[k]/comb(n,k)*conditional*target/source
                            assert record.probability == expected
                            count += 1
    return count


def mixture_controls():
    checks = 0
    for n in range(1, 8):
        for d in range(n+1):
            optima = layer_optima(n,d)
            for q in (Fraction(1,100), Fraction(1,8), Fraction(2,3)):
                p = binomial(n,q)
                lower, upper, proposal = importance_comparison(n,d,q)
                assert lower == max(1,sum(p[k]**2/optima[k][0] for k in range(n+1)))
                expected = [Fraction(0) for _ in p]
                for k, (_,h) in enumerate(optima):
                    for j,mass in enumerate(explicit_kernel(n,d,k,h)):
                        expected[j] += mass/(n+1)
                assert tuple(proposal) == tuple(expected)
                actual = sum(x*x/v for x,v in zip(p,proposal))
                assert lower <= actual <= upper <= (n+1)*lower
                checks += 1
    return checks


def projected_product_controls():
    checked = 0
    for n in range(1, 6):
        words = range(1 << n)
        for d in range(n+1):
            reserve = [sum(explicit_kernel(n, d, k, 0)[j] for k in range(n+1))/(n+1)
                       for j in range(n+1)]
            for ratio in (Fraction(1, 2), Fraction(1, 4)):
                q = ratio**2 / (7+ratio**2)
                target = binomial(n, q)
                # Project the literal product of its n one-bit amplitudes in the
                # full labeled basis before aggregating any of the source words.
                terms = {}
                for mask in words:
                    if mask.bit_count() <= d:
                        inner = sum(7**(n-x.bit_count()) * ratio**x.bit_count()
                                    * (-7)**(x & mask).bit_count() for x in words)
                        terms[mask] = inner / (8**n * 7**mask.bit_count())
                raw = [Fraction(0) for _ in target]
                for x in words:
                    amplitude = sum(c*(-7)**(x & mask).bit_count() for mask, c in terms.items())
                    raw[x.bit_count()] += 7**(n-x.bit_count()) * amplitude**2
                total = sum(raw)
                primary = [mass/total for mass in raw]
                value, weight, masses = physical.calibrated_projected_product(n, d, q)
                assert masses == tuple((1-weight)*a+weight*b for a,b in zip(primary,reserve))
                brute = []
                for j in range(n+1):
                    w = Fraction(1, 1 << j)
                    brute.append(sum(p*p/((1-w)*a+w*b)
                                     for p,a,b in zip(target,primary,reserve)))
                assert value == min(brute)
                checked += 1
    return checked


if __name__ == "__main__":
    print("Exact labeled PSD pencils and degree-sector count laws", layer_controls())
    print("Calibrated equal mixtures and reverse moments", mixture_controls())
    print("Native words, anchor traces, retained truth words and cold costs", native_controls())
    print("Full sampled words with exact native atom replay", draw_controls())
    print("Projected products against all dyadic reserve choices", projected_product_controls())
