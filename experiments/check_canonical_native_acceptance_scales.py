"""Check physical score decoding, total shift covers and the adjacent-layer certificate."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from check_succinct_signed_packets_for_circuit_acceptance import passes
from succinct_signed_packets_for_circuit_acceptance import PacketRing, score_constants


def score_scales(stats):
    rng = Random(4850)
    with localcontext() as ctx:
        ctx.prec = 80
        for m in range(4):
            k = 1 << m
            tables = range(1 << k) if m < 3 else (0, 1, 170, 254, 255, rng.randrange(1 << k))
            for table in tables:
                ring = PacketRing(m, lambda y: (table >> y) & 1)
                h = Fraction(table.bit_count(), k)
                for mode, width in (("raw", 1), ("bare", 19), ("decorated", 25)):
                    for y in range(k):
                        first = (3*k + y)*16
                        lit = ring.source_row(first)[0] if mode == "raw" else ring.native_row(first*width, mode=="decorated")[2]
                        assert (lit > 0) == bool(table >> y & 1)
                        stats["circuit bits read back through real signed indexers"] += 1
                    if mode == "raw":
                        lost = sum(not passes(ring.source_row(j), 0) for j in range(ring.rows))
                    else:
                        dec = mode == "decorated"
                        total = ring.sites+1+(13 if dec else 10)*ring.rows
                        full = sum(ring.optimal_bit(i, dec) << (i-1) for i in range(1, total+1))
                        lost = sum(not passes(ring.native_row(j, dec), full) for j in range(width*ring.rows))
                    stats["numbered clauses tested on the supplied physical optimum"] += width*ring.rows
                    score = Fraction(lost, width*ring.rows)
                    for sign in (-1, 0, 1):
                        supplied = score + Fraction(sign, 6400*width)
                        assert 64*width*supplied-7 == h+Fraction(sign, 100)
                        for atom in (False, True):
                            intercept, step = score_constants(m, mode, atom)
                            target = (intercept+step*table.bit_count())/k
                            observed = target+sign*abs(step)/200
                            recovered = (observed-intercept/k)/step
                            assert abs(recovered-Decimal(h.numerator)/h.denominator) <= Decimal("0.00500001")
                            stats["affine canonical tolerance endpoints"] += 1


def shifts(stats):
    for length in range(1, 4):
        size = 1 << length
        full = (1 << size)-1
        for marked in range(1 << size):
            translated = {sum(1 << (i ^ shift) for i in range(size) if marked >> i & 1)
                          for shift in range(size)}
            covers = {0}
            for budget in range(1, length+2):
                covers = {old | extra for old in covers for extra in translated}
                if budget * marked.bit_count() < size:
                    assert full not in covers
                if size*(size-marked.bit_count())**budget < size**budget:
                    assert full in covers
                stats["literal shift-cover endpoint implications"] += 1


def sensitive_centers(stats):
    # The selected answer may depend on all table bits even at a fixed weight.
    k = 16
    slack = 2
    choices = []
    for salt in (3, 5, 7, 11):
        answers = [max(0, min(k, x.bit_count() + ((x*salt) % (2*slack+1)) - slack)) for x in range(1<<k)]
        for x in (255, 4080, 65280, 43690):
            assert x.bit_count() == k//2
            answer = answers[x]
            lightest = min((i for i in range(1<<k) if answers[i] == answer), key=int.bit_count)
            assert lightest.bit_count() >= k//2-2*slack
            for j in range(k):
                if lightest >> j & 1:
                    assert answers[lightest ^ (1<<j)] != answer
                    stats["sensitive one-bit deletions for non-symmetric canonical choices"] += 1
        choices.append(answers[255])
    assert len(set(choices)) > 1 or len({answers[x] for x in range(1<<k) if x.bit_count()==8}) > 1


def layer_edges(stats):
    rng = Random(535)
    for k in (3, 4, 6, 9, 12):
        for j in range(k//4, 3*k//4):
            left = [x for x in range(1<<k) if x.bit_count()==j]
            right = [x for x in range(1<<k) if x.bit_count()==j+1]
            number = {word: index for index, word in enumerate(right)}
            rows = [sum(1<<number[x | (1<<i)] for i in range(k) if not (x >> i & 1)) for x in left]
            for i in range(k):
                paired = [x ^ (1<<i) for x in left if not (x >> i & 1)]
                assert len(paired)==len(set(paired)) and all(y in number for y in paired)
                stats["single-query restrictions with matching norm"] += 1
            l, r = len(left), len(right)
            edges = l*(k-j)
            assert edges == r*(j+1)
            if k <= 4:
                pairs = product(range(1<<l), range(1<<r))
            else:
                pairs = ((rng.getrandbits(l) | rng.getrandbits(l), rng.getrandbits(r) | rng.getrandbits(r))
                         for _ in range(60))
            for a, b in pairs:
                kept = sum((row & b).bit_count() for i, row in enumerate(rows) if a >> i & 1)
                assert kept >= edges - (l-a.bit_count())*(k-j) - (r-b.bit_count())*(j+1)
                stats["restricted adjacent-layer adversary edge bounds"] += 1
            if k % 4 == 0 and k//4 <= j < 3*k//4:
                assert (k-j)*(j+1) >= k*k/16
                assert l == comb(k,j)


def main():
    stats = Counter()
    score_scales(stats)
    shifts(stats)
    sensitive_centers(stats)
    layer_edges(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
