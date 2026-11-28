"""Literal packet weights, conditional source evidence and a raw Fourier-degree bound."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd, prod

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native


def literal_table(decorated):
    """Sum every microscopic completion of an anchored packet at t=2^-256."""
    anchor, width, blocks = print_native([(1, 2, 3)], decorated)
    masks = literal_masks(blocks[0])
    histograms = [[Counter() for _ in range(8)] for _ in range(2)]
    for word in range(1 << width):
        histograms[(word >> (anchor-1)) & 1][word & 7][loss(masks, word)] += 1
    by_count = {}
    for histograms_at_anchor in histograms:
        for word, histogram in enumerate(histograms_at_anchor):
            weight = sum(count << (256*(len(masks)-energy))
                         for energy, count in histogram.items())
            assert by_count.setdefault(word.bit_count(), weight) == weight
    common = gcd(*by_count.values())
    table = tuple(by_count[k]//common for k in range(4))
    assert all(7*right > 15*left for left, right in zip(table, table[1:]))
    return table, 1 << width


def reference_error_counts(incidences):
    """Integer error-count weights for independent sites of preferred odds (15/7)^r."""
    weights = [1]
    for r in incidences:
        new = [0]*(len(weights)+1)
        for j, count in enumerate(weights):
            new[j] += count*15**r
            new[j+1] += count*7**r
        weights = new
    return weights


def check_evidence(clauses, table):
    n = max(abs(v) for clause in clauses for v in clause)
    occurrences = Counter(v for clause in clauses for v in clause)
    preferred = {i-1: int(occurrences[i] > 0) for i in range(1, n+1)
                 if bool(occurrences[i]) != bool(occurrences[-i])}
    goal = sum(bit << i for i, bit in preferred.items())
    incidences = [occurrences[i+1]+occurrences[-i-1] for i in range(n)]
    source = []
    for word in range(1 << n):
        counts = (sum(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in clause)
                  for clause in clauses)
        source.append(prod(table[j] for j in counts))

    @cache
    def evidence(mask, values):
        if mask == (1 << n)-1:
            return source[values]
        bit = (mask+1) & ~mask
        return evidence(mask | bit, values) + evidence(mask | bit, values | bit)

    @cache
    def reference(free):
        return reference_error_counts(incidences[i] for i in free)

    odds = tails = moments = 0
    for pins in product((-1, 0, 1), repeat=n):
        mask = sum(1 << i for i, pin in enumerate(pins) if pin != -1)
        values = sum(1 << i for i, pin in enumerate(pins) if pin == 1)
        free = tuple(i for i in preferred if pins[i] == -1)
        if not free:
            continue
        for i in free:
            bit = 1 << i
            yes = evidence(mask | bit, values | (goal & bit))
            no = evidence(mask | bit, values | (~goal & bit))
            assert 7**incidences[i]*yes > 15**incidences[i]*no
            odds += 1
        free_mask = sum(1 << i for i in free)
        hist = [0]*(len(free)+1)
        for word, weight in enumerate(source):
            if word & mask == values:
                hist[((word ^ goal) & free_mask).bit_count()] += weight
        base = reference(free)
        total, base_total = evidence(mask, values), sum(base)
        assert sum(hist) == total
        for j in range(1, len(hist)):
            assert sum(hist[j:])*base_total <= sum(base[j:])*total
            tails += 1
        exponential = [3**(len(free)-j) for j in range(len(hist))]
        assert sum(w*a for w, a in zip(hist, exponential))*base_total >= (
            sum(w*a for w, a in zip(base, exponential))*total)
        moments += 1
    return len(source), odds, tails, moments


def fourier_checks():
    u, z = Fraction(3375, 3718), Fraction(4, 5)**5
    a, b = (1+z)/2, (1-z)/2
    upper = Fraction(4, 5)*(1+2*u)**2*Fraction(35, 36)
    first = upper-a
    determinant = first*(upper-9*a)-(3*b)**2
    assert first > 0 and determinant > 0
    # Project a preferred assignment on the first m sites, leaving two sites free.
    # On this event each Walsh character supported on those sites takes its target sign.
    examples = 0
    for m in range(1, 7):
        target = sum(1 << i for i in range(0, m, 2))
        for d in range(m+1):
            modes = [s for s in range(1 << m) if s.bit_count() <= d]
            event = total = 0
            for word in range(1 << (m+2)):
                amplitude = sum((-1)**((s & (word ^ target)).bit_count()) for s in modes)
                # The two high bits carry no evidence and remain free.
                total += amplitude**2
                if word % (1 << m) == target:
                    event += amplitude**2
            assert Fraction(event, total) == Fraction(sum(comb(m, j) for j in range(d+1)), 1 << m)
            examples += 1
    return first, determinant, examples


if __name__ == "__main__":
    mixed = [(1, -2, 3), (1, 3, -4), (1, -3, 4), (-2, -3, -5),
             (-2, 4, 5), (-3, -4, 5), (1, -4, 5)]
    cycles = [[tuple(1+(i+j) % n for j in range(3)) for i in range(n)] for n in (4, 5, 6)]
    for decorated in (False, True):
        table, native = literal_table(decorated)
        controls = [check_evidence(rows, table) for rows in (*cycles, mixed)]
        print("Decorated", decorated, "microscopic words", native,
              "source words, conditional odds, count tails, exponential moments", tuple(map(sum, zip(*controls))))
    print("Positive Fourier minor and determinant, exact projected assignments", fourier_checks())
