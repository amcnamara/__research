"""Cyclic register identities and exact dominated atoms for the shortened head circuit."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, product
from math import prod

from alternating_heads_in_native_phases import AlternatingHeadCycle
from windowed_native_orientation_circuit import attempt, window_herald, window_registers


@cache
def bits(k, word):
    return tuple((word >> i) & 1 for i in range(k))


def shift(word, amount, k):
    amount %= k
    return ((word << amount) | (word >> (k-amount))) & ((1 << k)-1)


def circuit(k, p, marks, values, changes):
    """Simultaneous basis action, with the three-bit local counters stored in bit planes."""
    heads = low = middle = high = 0
    for _ in range(p):
        heads ^= marks & values & ~(low | middle | high)
        high ^= marks & middle & low
        middle ^= marks & low
        low ^= marks
        values = shift(values ^ changes, 1, k)
        marks = shift(marks, 1, k)
    return heads, marks, values, changes


def predecessors(k, p, marks, changes):
    """Initial seed mask and transported affine offset contributing at each head."""
    terms = []
    for i in range(k):
        seen = path = offset = seeds = 0
        for back in range(p):
            j = (i-back) % k
            if marks & (1 << j):
                if seen % 8 == 0:
                    seeds |= 1 << j
                    offset ^= path
                seen += 1
            path ^= (changes >> ((j-1) % k)) & 1
        terms.append((seeds, offset))
    return terms


def register_controls():
    checks = wraps = 0
    for k, windows in ((4, (1, 2, 3, 4)), (6, (4, 5, 6)), (10, (9, 10))):
        masks = range(1 << k) if k < 10 else (1023, 1022, 511, 255)
        differences = range(1 << k) if k < 10 else (0, 3, 513, 1023)
        # At k=6 and 10 use the affine basis of initial orientations.
        seeds = range(1 << k) if k == 4 else (0, *(1 << i for i in range(k)))
        for p, marks, changes in product(windows, masks, differences):
            terms = predecessors(k, p, marks, changes)
            wraps += sum(s.bit_count() > 1 for s, _ in terms)
            for values in seeds:
                heads, moved, carried, retained = circuit(k, p, marks, values, changes)
                expected = sum((offset ^ ((values & s).bit_count() % 2)) << i
                               for i, (s, offset) in enumerate(terms))
                assert heads == expected and shift(moved, -p, k) == marks
                assert retained == changes
                if p >= 4:
                    assert window_registers(bits(k, marks), bits(k, values), bits(k, changes), p) == (
                        bits(k, heads), bits(k, moved), bits(k, carried))
                for _ in range(p):
                    carried = shift(carried, -1, k) ^ retained
                assert carried == values
                checks += 1
    assert wraps
    return checks, wraps


def blocks(k, p):
    b = p//2
    count = (k+b-1)//b
    lengths = [k//count + (i < k % count) for i in range(count)]
    return tuple(range(end-size, end) for end, size in zip(accumulate(lengths), lengths))


def geometry_controls():
    masks = windows = 0
    for k in range(4, 19):
        for p in range(4, k+1):
            partition = blocks(k, p)
            assert all(p//2 <= 2*len(block) and len(block) <= p//2 for block in partition)
            for positions in product(*partition):
                marks = sum(1 << i for i in positions)
                for i in range(k):
                    predecessors_mask = shift((1 << p)-1, i-p+1, k)
                    assert 1 <= (marks & predecessors_mask).bit_count() <= 8
                    windows += 1
                masks += 1
    return masks, windows


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s-1) & mask


def atom_controls(k, p, odds_list):
    """Enumerate every input. Unmarked orientation bits have multiplicity 2^(k-|M|)."""
    b = p//2
    partition = blocks(k, p)
    masks = [sum(1 << i for i in block) for block in partition]
    ordinary = [Counter() for _ in range(1 << k)]
    good = [Counter() for _ in ordinary]
    heralded = [Counter() for _ in ordinary]
    seed_total = (2*b)**k
    match = Fraction(prod(len(block) for block in partition)*(b-1)**(k-len(masks)),
                     b**k * 2**(len(masks)-1))
    covered = {marks for marks in range(1 << k) if all(
        1 <= (shift(marks, i, k) & ((1 << p)-1)).bit_count() <= 8 for i in range(k))}
    herald_mass = sum(Fraction((b-1)**(k-m.bit_count()), b**k * 2**(m.bit_count()-1))
                      for m in covered)
    assert herald_mass >= match
    for changes in range(1 << k):
        # Compute a seam-rooted orientation directly from the original named differences.
        gauge = sum(((changes & ((1 << i)-1)).bit_count() % 2) << i for i in range(k))
        even = changes.bit_count() % 2 == 0
        for marks in range(1 << k):
            left = k-marks.bit_count()
            multiplicity = (2*(b-1))**left
            for seeds in subsets(marks):
                heads, moved, carried, retained = circuit(k, p, marks, seeds, changes)
                restored = shift(moved, -p, k)
                one_each = all((mask & restored).bit_count() == 1 for mask in masks)
                wraps_correctly = (heads ^ shift(heads, -1, k)) == retained
                accepted = one_each and wraps_correctly
                agree = (seeds ^ gauge) & marks
                assert accepted == (one_each and even and agree in (0, marks))
                flag = window_herald(bits(k, heads), bits(k, moved), bits(k, carried), bits(k, retained), p)
                assert flag == (marks in covered and even and agree in (0, marks))
                ordinary[changes][heads] += multiplicity
                if flag:
                    heralded[changes][heads] += multiplicity
                if accepted:
                    assert heads == (gauge if agree == 0 else gauge ^ ((1 << k)-1))
                    good[changes][heads] += multiplicity
        assert sum(ordinary[changes].values()) == seed_total
        assert Fraction(sum(good[changes].values()), seed_total) == (match if even else 0)
        assert Fraction(sum(heralded[changes].values()), seed_total) == (herald_mass if even else 0)
        if even:
            assert len(good[changes]) == 2 and len(set(good[changes].values())) == 1

    checks = 0
    for odds in odds_list:
        wall, edge = odds.numerator, odds.denominator
        weights = [wall**(k-j.bit_count())*edge**j.bit_count() for j in range(1 << k)]
        total = seed_total*(wall+edge)**k
        parity_mass = Fraction((edge+wall)**k+(edge-wall)**k, 2*(edge+wall)**k)
        success = match*parity_mass
        z = (1+odds)**k+(1-odds)**k
        for x in range(1 << k):
            count = k-(x ^ shift(x, -1, k)).bit_count()
            target = odds**count/z
            accepted = sum(w*row[x] for w, row in zip(weights, good))
            flagged = sum(w*row[x] for w, row in zip(weights, heralded))
            density = sum(w*row[x] for w, row in zip(weights, ordinary))
            assert Fraction(accepted, total) == success*target
            assert Fraction(flagged, total) == herald_mass*parity_mass*target
            assert density >= flagged >= accepted > 0
            checks += 1
    return len(ordinary), checks


def attempt_controls():
    class Tape:
        def __init__(self, draws):
            self.draws = iter(draws)

        def randrange(self, limit):
            expected, value = next(self.draws)
            assert expected == limit and 0 <= value < limit
            return value

    count = 0
    for decorated in (False, True):
        model = AlternatingHeadCycle(4, decorated)
        odds = model.wall_odds
        for marks, seeds, changes in product((0, 1, 5, 15), (0, 14, 15), (0, 9, 11)):
            tape = Tape([(2, 1-v) for v in bits(4, marks)]
                        + [(2, v) for v in bits(4, seeds)]
                        + [(odds.numerator+odds.denominator, v*odds.numerator) for v in bits(4, changes)])
            actual = attempt(model, 4, tape)
            heads, moved, values, diff = circuit(4, 4, marks, seeds, changes)
            expected = window_herald(bits(4, heads), bits(4, moved), bits(4, values), bits(4, diff), 4)
            assert actual == (bits(4, heads), expected) and next(tape.draws, None) is None
            count += 1
    return count


if __name__ == "__main__":
    print("Register laws and modulo-eight repeat predecessors", register_controls())
    print("Balanced masks and covered cyclic windows", geometry_controls())
    native = [AlternatingHeadCycle(4, decorated).wall_odds for decorated in (False, True)]
    fixtures = [(4, 4, [Fraction(2, 5), *native])]
    fixtures += [(6, p, [Fraction(2, 5)]) for p in (4, 5, 6)]
    checks = [atom_controls(*args) for args in fixtures]
    print("Wall-conditional success masses and normalized dominated atoms", tuple(map(sum, zip(*checks))))
    print("Full native attempt input tapes", attempt_controls())
