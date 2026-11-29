"""Exact controls for the period-three last-mark floor and optimal raw repairs."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_padded_xor_physical_completion import fixture
from editing_untouched_triples import edit_table, gain_slots, slot_loss
from interior_selector_marginal import private
from native_loss_after_pin_reversal import trailing_rows


def holds(row, word):
    return int(any(word[abs(v)] == (v > 0) for v in row))


def literal_checks():
    rng = Random(21466)
    rho = F(342, 341)
    counts = [0, 0, 0]
    for n in (3, 6):
        source = [tuple(v + 1 for v in row) for row in trailing_rows(n)]
        for repeat in (1, 2):
            rows, original, raw, _ = fixture(source, [], repeat, 1, 912 + n)
            for i, site in enumerate(raw):
                first = sum(row[0] == site for row in original)
                assert first == (0, 2, 1)[i % 3]
                affected = [row for row in rows if any(abs(v) == site for v in row)]
                neighbors = sorted({abs(v) for row in affected for v in row} - {site})
                maximum = repeat * (4 + first)
                floor = 1 / (1 + rho**maximum)
                attained = 0
                for assignment in product(range(2), repeat=len(neighbors)):
                    word = dict(zip(neighbors, assignment))
                    old = [holds(row, word | {site: 0}) for row in affected]
                    new = [holds(row, word | {site: 1}) for row in affected]
                    changes = sum(x != y for x, y in zip(old, new))
                    assert changes <= maximum
                    attained = max(attained, changes)
                    counts[0] += 1
                    if rng.randrange(17) != 0 and changes != maximum:
                        continue
                    # The conditional depends only on the literal private-edge
                    # ratios. All spacers and endpoint fields cancel exactly.
                    endpoints = [(rng.randrange(3), rng.randrange(3)) for _ in old]
                    masses = [prod(private(bit)[u][v] for bit, (u, v) in zip(bits, endpoints))
                              for bits in (old, new)]
                    odds = F(masses[1], masses[0])
                    exponent = sum(
                        (private(y)[u][v] > private(x)[u][v]) -
                        (private(y)[u][v] < private(x)[u][v])
                        for x, y, (u, v) in zip(old, new, endpoints)
                    )
                    assert odds == rho**exponent
                    pzero = 1 / (1 + odds)
                    assert floor <= pzero <= 1 - floor
                    counts[1] += 1
                    for mark in (F(0), floor / 2, floor, (floor + pzero) / 2,
                                 pzero, (1 + pzero) / 2):
                        bit = int(mark >= pzero)
                        assert not (mark < floor and bit)
                        counts[2] += 1
                assert attained == maximum
    return counts


def optimistic_word(mask, n, budget):
    """Put ones outside the forced mask, then clear the most triple starts."""
    cyclic = (1 << n) - 1
    if mask == cyclic:
        runs = [(0, n)]
    else:
        cut = next(i for i in range(n) if not (mask >> i & 1))
        runs, length = [], 0
        for pos in range(cut + 1, cut + n + 1):
            if mask >> (pos % n) & 1:
                length += 1
            else:
                if length >= 3:
                    runs.append((pos - length, length - 2))
                length = 0
    choices = []
    for start, triples in runs:
        for offset in range(0, triples, 3):
            gain = min(3, triples - offset)
            choices.append((gain, (start + offset + gain - 1) % n))
    word = cyclic ^ mask
    for _, site in sorted(choices, reverse=True)[:budget]:
        word |= 1 << site
    return word


def record_checks():
    counts = dict(repairs=0, score_reconstructions=0, finite_means=0)
    for n in (3, 6, 9):
        table = edit_table(n)
        slots = [gain_slots(mask, n) for mask in range(1 << n)]
        clauses = trailing_rows(n)
        for mask, gains in enumerate(slots):
            for budget, optimum in enumerate(table[mask]):
                word = optimistic_word(mask, n, budget)
                assert (word & mask).bit_count() <= budget
                literal_loss = sum(all(not (word >> v & 1) for v in row) for row in clauses)
                assert literal_loss == optimum == slot_loss(gains, budget)
                counts["repairs"] += 1
                counts["score_reconstructions"] += len(clauses)
        for probabilities in ((F(1, 5), F(1, 8), F(1, 6)),
                              tuple(1 / (1 + F(342, 341)**(4+j)) for j in (0, 2, 1))):
            e = prod(probabilities)
            hsum, bsum, fsum, total = (F(0),) * 4
            for mask, (b1, b2, b3) in enumerate(slots):
                mass = prod(u if mask >> i & 1 else 1-u
                            for i, u in enumerate(probabilities * (n // 3)))
                total += mass
                hsum += mass * (b1 + b2 + b3)
                bsum += mass * b3
                fsum += mass * (b1 + 2*b2 + 3*b3)
            assert total == 1 and fsum == n*e
            all_forced_gains = (n//3) * e**(n//3)
            finite_h = all_forced_gains
            finite_b = all_forced_gains
            for i, u in enumerate(probabilities * (n // 3)):
                finite_h += (1-u) * sum(e**j for j in range(1, (n-1)//3 + 1))
                tail = probabilities[(i+1)%3] * probabilities[(i+2)%3]
                finite_b += (1-u) * tail * sum(e**j for j in range(1, (n-3)//3 + 1))
            assert hsum == finite_h and bsum == finite_b
            counts["finite_means"] += 3
    return counts


if __name__ == "__main__":
    print("literal toggle words, private-pair scores, forced-mark comparisons", literal_checks())
    print(record_checks())
