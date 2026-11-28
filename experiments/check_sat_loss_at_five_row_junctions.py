"""Literal SAT-loss and finite-temperature checks for signed five-row junctions."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


BITS = (0, 1)
TRIPLES = tuple(product(BITS, repeat=3))


def print_native(clauses, decorated):
    source_count = max(abs(x) for row in clauses for x in row)
    anchor = source_count + 1
    last = anchor
    blocks = []
    for clause in clauses:
        rows = []
        vertex = anchor
        for literal in clause:
            target, right, helper = range(last + 1, last + 4)
            last = helper
            for endpoint in (literal, right):
                rows.extend(((vertex, -target, endpoint), (-vertex, target, endpoint)))
            rows.append((literal, right, helper))
            if decorated:
                last += 1
                rows.extend(((vertex, target, last), (-vertex, -target, -last)))
            vertex = target
        last += 1
        for pad in (last, -last):
            rows.extend(((anchor, vertex, pad), (-anchor, -vertex, pad)))
        blocks.append(rows)
    assert all(len(row) == len(set(map(abs, row))) == 3 for rows in blocks for row in rows)
    return anchor, last, blocks


def literal_masks(rows):
    return [(sum(1 << (x-1) for x in row if x > 0),
             sum(1 << (-x-1) for x in row if x < 0)) for row in rows]


def loss(masks, word):
    return sum((word & positive) == 0 and (word & negative) == negative
               for positive, negative in masks)


def local_weight(truth, difference, t, decorated):
    if truth:
        weight = 2 * (1 + t**difference)
    else:
        weight = t**difference * ((1+t)*t**difference + 2)
    if decorated:
        weight *= 2 if difference else 1+t
    return weight


def clause_weight(truth, t, decorated):
    return sum(t**int(sum(bits) % 2 == 0)
               * prod(local_weight(a, b, t, decorated) for a, b in zip(truth, bits))
               for bits in TRIPLES)


def literal_controls(decorated):
    clause = (-1, 2, -3)
    anchor, last, blocks = print_native([clause], decorated)
    masks = literal_masks(blocks[0])
    count = 0
    for source in range(8):
        truth = tuple(((source >> (abs(x)-1)) & 1) ^ (x < 0) for x in clause)
        for root in BITS:
            pinned = source | (root << (anchor-1))
            hist = Counter(loss(masks, pinned | (rest << anchor))
                           for rest in range(1 << (last-anchor)))
            assert min(hist) == int(not any(truth))
            for t in (Fraction(1, 2), Fraction(1, 1 << 256)):
                assert sum(m*t**d for d, m in hist.items()) == 2*clause_weight(truth, t, decorated)
            count += sum(hist.values())
    return count


def main():
    for decorated, floor, cap in ((False, 18, 128), (True, 36, 257)):
        assignments = literal_controls(decorated)
        upper_t = Fraction(1, 4096)
        for truth in TRIPLES:
            h = clause_weight(truth, upper_t, decorated)
            assert h / upper_t**int(not any(truth)) < cap
            if any(truth):
                assert clause_weight(truth, Fraction(0), decorated) >= floor
        t = Fraction(1, 1 << 256)
        by_count = [clause_weight((1,)*k + (0,)*(3-k), t, decorated) for k in range(4)]
        h0, h1, h2, h3 = by_count
        assert (1 << 244) * h0 * h2**3 < h1**3 * h3
        for i in range(3):
            for j in range(i+1, 3):
                marginals = [Counter((b[i], b[j]) for b in TRIPLES if sum(b) % 2 == p)
                             for p in BITS]
                assert marginals[0] == marginals[1]
        ratios = []
        forbidden_rows = [tuple(-(i+1) if value else i+1 for i, value in enumerate(bits))
                          for bits in TRIPLES]
        for rows in (forbidden_rows[1:], forbidden_rows):
            s = len(rows)
            anchor, last, blocks = print_native(rows, decorated)
            named = {abs(v) for block in blocks for row in block for v in row}
            assert named == set(range(1, last+1)) and anchor == 4
            assert last == 4 + (10+3*decorated)*s
            assert sum(map(len, blocks)) == (19+6*decorated)*s
            source_minima = []
            partition = 0
            for source in TRIPLES:
                patterns = [tuple(source[abs(x)-1] ^ (x < 0) for x in row) for row in rows]
                source_minima.append(sum(not any(p) for p in patterns))
                partition += prod(clause_weight(p, t, decorated) for p in patterns)
            assert min(source_minima) == int(s == 8)
            normalized = partition / floor**s
            if s == 8:
                assert normalized < Fraction(1, 1 << (18*s))
            else:
                assert normalized >= 1
            power = normalized.numerator.bit_length()-normalized.denominator.bit_length()
            if normalized < Fraction(2)**power:
                power -= 1
            ratios.append(power)
        print("NAE", decorated, "literal assignments", assignments,
              "normalized floor(log2 Z) on seven/eight-clause sources", *ratios)


if __name__ == "__main__":
    main()
