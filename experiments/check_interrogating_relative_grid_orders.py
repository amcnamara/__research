"""Exact finite checks of classical and coherent row interrogation on repeated grid signs."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
from random import Random

from crossed_control_rows_on_the_xor_path import CONTROLS, PrintedXorRing
from relative_readouts_on_frustrated_grids import TiledGrid
from sat_bit_from_ordered_neutral_cycles import RepeatedCutOrder


def character(subset, word):
    return -1 if (subset & word).bit_count() % 2 else 1


def signs_for_blocks(side, word):
    k = side**2
    repeat_side = 1+isqrt(k.bit_length()-1)
    cells = side*repeat_side
    owners = [(i//repeat_side)*side+j//repeat_side for i in range(cells) for j in range(cells)]
    return cells, owners, [(word >> owner) & 1 for owner in owners]


def native_phase_oracle():
    # The true and baseline rows are binary output pins. Encode each signed
    # literal by twice its absolute name plus its negative-sign flag.
    def encode(row, field_bits):
        assert len(row) == 2
        return sum((2*abs(v)+int(v < 0)) << (i*field_bits) for i, v in enumerate(row))
    side, count = 2, 0
    for word in range(1 << side**2):
        cells, owners, signs = signs_for_blocks(side, word)
        grid = TiledGrid(2*cells, 2*cells, signs, 3)
        template = TiledGrid(2*cells, 2*cells, [0]*len(owners), 3)
        ring = PrintedXorRing(grid.width, 200000, 190)
        printer = RepeatedCutOrder(grid, ring)
        width = (4*(ring.raw+ring.selectors)).bit_length()
        for i, edge in enumerate(template.probe_terms):
            pos = 8*CONTROLS**2*template.term_offsets[edge]+1
            site = template.term_ports[edge][1]
            baseline, alternate = (encode(ring.row((site^b)*CONTROLS*ring.repeats), width)
                                   for b in (0, 1))
            diff = baseline ^ alternate
            assert diff
            mask = diff & -diff
            answer = encode(ring.row(printer.original(pos)), width)
            phase = character(mask, baseline)*character(mask, answer)
            assert phase == character(1 << owners[i], word)
            count += 1
    return count


def interrogation():
    probabilities = 0
    for k in range(1, 8):
        full = 1 << k
        for budget in range(k+1):
            support = [s for s in range(full) if s.bit_count() <= budget]
            # Walsh transform of the truncated unit-vector numerator. Row
            # queries apply one phase per visited sign in a subset.
            spectrum = [sum(character(s, x) for s in support) for x in range(full)]
            for difference in range(full):
                direct = 0
                for weight in range(budget+1):
                    d = difference.bit_count()
                    direct += sum((-1)**j*comb(d, j)*comb(k-d, weight-j)
                                  for j in range(max(0, weight-k+d), min(weight, d)+1))
                assert spectrum[difference] == direct
            denom = full*len(support)
            assert sum(v*v for v in spectrum) == denom
            assert F(spectrum[0]**2, denom) == F(len(support), full)
            assert max(v*v for v in spectrum) <= len(support)**2
            probabilities += full
    return probabilities


def linear_span(vectors):
    words = [0]
    for v in vectors:
        if v in words:
            return None
        words += [w^v for w in words]
    return words


def advice_subspaces():
    tests = probabilities = 0
    for k in range(1, 6):
        full = 1 << k
        for m in range(k+1):
            # Enumerate distinct subspaces once, keeping a coordinate basis.
            spaces = {}
            for basis in combinations(range(1, full), m):
                words = linear_span(basis)
                if words is not None:
                    spaces.setdefault(frozenset(words), basis)
            for budget in range(k+1):
                support = [s for s in range(full) if s.bit_count() <= budget]
                best = {}
                for basis in spaces.values():
                    reps = {}
                    for s in support:
                        restriction = sum(((s&v).bit_count() % 2) << i for i, v in enumerate(basis))
                        reps.setdefault(restriction, s)
                    if len(reps) > len(best):
                        best, chosen = reps, basis
                dim = len(support)
                assert F(1 << m, len(best)) <= 1+F((1 << m)-1, dim)
                words = linear_span(chosen)
                shift = full-1
                for message, h in enumerate(words):
                    signword = shift ^ h
                    numerators = []
                    for reported in range(1 << m):
                        numerators.append(sum(character(s, signword)*character(s, shift)*character(t, reported)
                                              for t, s in best.items()))
                    assert sum(v*v for v in numerators) == (1 << m)*len(best)
                    assert numerators[message] == len(best)
                    probabilities += len(numerators)
                tests += 1
    return tests, probabilities


def adaptive_classical():
    comparisons = 0
    rng = Random(10523)
    for k in range(1, 8):
        full = 1 << k
        for budget in range(k+1):
            masks = [rng.randrange(full) for _ in range(7)]
            laws = []
            for word in range(full):
                outcomes = Counter()
                for seed, mask in enumerate(masks):
                    output, query = mask, seed % k
                    for t in range(budget):
                        hit = (word >> query) & 1
                        output ^= (hit ^ (t % 2)) << ((query+seed) % k)
                        query = (2*query+1+hit+seed) % k
                    outcomes[output] += 1
                laws.append(outcomes)
            common = sum(laws, Counter())
            for outcome in laws:
                for x, mass in outcome.items():
                    assert full*mass <= (1 << budget)*common[x]
                    comparisons += 1
    return comparisons


def moments():
    # Use exact independent noisy reports for small instances. An additional
    # target-dependent microscopic bit tests the same lower and upper costs
    # when the guessed input's full law is drawn, with no final correction.
    tested = 0
    for k in range(1, 5):
        full = 1 << k
        p = F(1, 64)
        targets = []
        for word in range(full):
            masses = []
            for x in range(full):
                d = (word^x).bit_count()
                q = F(1+(x^word).bit_count(), k+2)
                likelihood = p**d*(1-p)**(k-d)
                masses.extend((likelihood*(1-q), likelihood*q))
            targets.append(masses)
        for budget in range(k+1):
            support = [s for s in range(full) if s.bit_count() <= budget]
            for quantum in (False, True):
                if quantum:
                    guesses = [F(sum(character(s, d) for s in support)**2, full*len(support))
                               for d in range(full)]
                else:
                    guesses = [F(1, 1 << (k-budget)) if d % (1 << budget) == 0 else 0 for d in range(full)]
                for word in range(full):
                    proposal = [sum(guesses[word ^ h]*targets[h][i] for h in range(full))
                                for i in range(2*full)]
                    c = sum(t*t/q for t, q in zip(targets[word], proposal))
                    assert (1-p)**(2*k)/guesses[0] <= c <= 1/guesses[0]
                    tested += 1
    return tested


if __name__ == "__main__":
    print("Coherent sign phases from literal native rows", native_phase_oracle(), flush=True)
    print("Interrogation outcomes compared with direct subset sums", interrogation(), flush=True)
    print("Advice subspace bounds and Fourier probabilities", advice_subspaces(), flush=True)
    print("Randomized adaptive classical output comparisons", adaptive_classical(), flush=True)
    print("Full reverse moments with a layout-dependent microscopic bit", moments(), flush=True)
