"""Independent signed expansions, exact quadratic sums, and printed comparator outputs."""

from collections import Counter
from itertools import product
from random import Random

from check_single_order_quaternary_witnesses import clause_cost
from frobenius_fiber_contrasts import gauss_sum
from uniform_quadratic_witnesses_on_comparator_prints import AlternatingQuadraticWitnesses


def signed_expansions():
    best = {0: (0, 1)}
    for j in range(15):
        following = {}
        for value, (weight, multiplicity) in best.items():
            for digit in (-1, 0, 1):
                v = value+(digit << j)
                cost = weight+bool(digit)
                if v not in following or cost < following[v][0]:
                    following[v] = cost, multiplicity
                elif cost == following[v][0]:
                    following[v] = cost, following[v][1]+multiplicity
        best = following
    comparisons = 0
    for k in range(1, 8):
        base = (4**k-1)//3
        for j in range(15-2*(k-1)):
            assert best[base << j] == (k, 1)
            comparisons += 1
        assert best[base+1][0] == k
    return len(best), comparisons


def gauss_profiles():
    checked = 0
    for terms in (2, 4, 8, 16):
        lift = AlternatingQuadraticWitnesses(terms)
        n = 2*sum(lift.widths)
        spectrum = []
        for selected in range(1 << lift.rank):
            def value(word):
                sign = 0
                for j, width in enumerate(lift.widths):
                    mask = (1 << width)-1
                    x, y = word & mask, (word >> width) & mask
                    if selected & (1 << j):
                        sign ^= (x & y).bit_count() % 2
                    word >>= 2*width
                return sign
            spectrum.append(gauss_sum(n, value))
            checked += 1
        total = sum(spectrum) >> lift.rank
        assert total == lift.source.total << lift.multiplicity_bits
        assert lift.multiplicity_bits == 2*(terms-1)-lift.rank
        assert sorted(v.bit_length()-1 for v in spectrum) == list(range(n//2, n+1, 2))
    return checked


def full_words():
    rng = Random(21873)
    joint = scored = distinct = 0
    print_sizes = []
    for terms in (2, 4):
        law = AlternatingQuadraticWitnesses(terms)
        source = law.source
        groups = [[(x, y) for x, y in product(range(1 << width), repeat=2)
                   if not (x & y).bit_count() % 2] for width in law.widths]
        weights = Counter(law.label(pairs) for pairs in product(*groups))
        assert set(weights) == set(range(source.total))
        assert set(weights.values()) == {1 << law.multiplicity_bits}
        joint += sum(weights.values())
        rows = source.printer.rows()
        all_words = set()
        for z in range(source.total):
            word = source.named(z)
            assert not clause_cost(rows, word)
            switch, old = source.printer.read(word)
            if z < source.bound:
                assert switch == 1 and (old & ((1 << source.width)-1)) == z
                assert not clause_cost(source.formula, old)
            else:
                phase = z-source.bound
                assert all(((word >> (2*v)) & 3) == phase for v in range(source.printer.register_count))
            all_words.add(word)
            scored += len(rows)
        distinct += len(all_words)
        assert len(all_words) == source.total
        assert all(law.draw(rng) in all_words for _ in range(4))
        print_sizes.append((terms, len(rows), source.printer.width, len(all_words)))
    return joint, scored, distinct, print_sizes


if __name__ == "__main__":
    print("signed minima and unique shifted expansions", signed_expansions(), flush=True)
    print("complete quadratic character sums", gauss_profiles(), flush=True)
    print("padded labels, signed row scores and complete words", full_words(), flush=True)
