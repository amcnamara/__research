"""Actual Hamming locations versus pre-announced shifts in a cubic test.

Only entropy and information diagnostics use floats.  The binary linear
image calculation and its Fourier inequalities use integer arithmetic.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import fsum
from random import Random

from charging_information_on_a_tree_of_measured_cubic_totals import (
    Layout, balls, cubic, decode, linear, moment, scores, tree,
)
from measuring_information_between_cubic_partial_totals_before_selection import (
    entropy, product_test, record_price,
)


def powers(b):
    mask = (1 << b)-1
    d = {y & mask: y >> b for y in cubic(b)}
    return [d[x] for x in range(mask+1)]


def ball(b, r):
    return frozenset(i for i in range(1 << b) if i.bit_count() <= r)


def actual_product(b):
    q = 1 << b
    graph = cubic(b)
    # Each side has an independent flag in every binary coordinate.
    q2 = q*q
    row = record_price({(u, v): 1 for u in range(q2) for v in range(q2)})
    assert row[6] == 0
    for errors in ({1}, ball(b, 1)):
        shifted = {e: {y ^ (e << b) for y in graph} for e in errors}
        for one in shifted.values():
            product_test(row, one, 0, 4*b)
        broad = set.union(*shifted.values())
        diff = Counter(u ^ v for u in broad for v in broad if u != v)
        mx = tuple(max((count for d, count in diff.items() if bool(d % q) == j), default=0)
                   for j in (0, 1))
        passed = True
        try:
            product_test(row, broad, 0, 4*b)
        except AssertionError:
            passed = False
        assert passed == (len(errors) <= 4)
        hits = sum(u ^ v in broad for u, v in row[5])
        assert hits*q == q2*q2*len(errors)
        # Reconditioning just this one cut on zero error creates b bits.
        known = record_price({(u, u ^ y): 1 for u in range(q2) for y in graph})
        assert known[6] == b * known[0]
        print("cut", b, "shifts", len(errors), "max differences", mx, "moment",
              hits*q//(q2*q2), "old product check", passed, "I and I|error", 0, b)


def hidden(b, r):
    """Keep one price table per cut even while using error-specific code lengths."""
    q = 1 << b
    graph, allowed, cube = cubic(b), ball(b, r), powers(b)
    t = Layout(2*b, tree(list(range(2*b))))
    cols = [1 << i for i in range(2*b)]
    # Zero error heavy, then *all* shifts in the other arm.
    outcomes = [(y ^ (e << b), 1+(q*q-q if e == 0 else 0), e in allowed)
                for e in range(q) for y in graph]
    rows = scores(t, cols, outcomes)
    total = sum(f for z, f, ok in outcomes)
    info = fsum(row[6] for row in rows.values())/total
    price = Counter()
    mass = Counter()
    tests = Counter()
    for z, f, ok in outcomes:
        if not ok:
            continue
        e = (z >> b) ^ cube[z % q]
        assert e in allowed
        mass[e] += f
        w, s = {}, {}
        for d in t.edges:
            u = z & t.leaf_mask[d]
            v = z ^ u
            w[d] = rows[d][5][u, v]
            s[d], s[d[::-1]] = rows[d][3][u], rows[d][4][v]
        price[e] += f*sum(w.values())
        loss = max(0, max(moment(s[d], s[d[::-1]], t.m)-w[d] for d in t.edges))
        # Exercise geometry at realized slack. Universal bound is much larger here.
        for threshold in (1, 3):
            ans = balls(t, w, s, threshold, loss, 2)
            tests[ans is None] += 1
            if ans is not None:
                decode(t, cols, {y ^ (e << b) for y in graph}, rows,
                       w, loss, threshold, z, ans)
            else:
                d = next(d for d in t.edges if w[d] < threshold
                         and min(s[d], s[d[::-1]]) > w[d]+loss)
                assert max(s[d], s[d[::-1]]) < 2*(threshold+loss)
                assert z ^ (e << b) in graph
    assert sum(price.values()) <= sum(row[7] for row in rows.values()) <= total*info+1e-7
    assert set(mass) == allowed
    print("hidden", b, r, "p", Fraction(sum(mass.values()), total),
          "H(error)", round(entropy(mass.values()), 7), "I", round(info, 7),
          "paid/attempt", round(sum(price.values())/total, 7), "boundary/direct", tests[0], tests[1])


def walsh(xs):
    out = list(xs)
    step = 1
    while step < len(out):
        for a in range(0, len(out), 2*step):
            for j in range(a, a+step):
                out[j], out[j+step] = out[j]+out[j+step], out[j]-out[j+step]
        step *= 2
    return out


def span(basis):
    vs = {0}
    for a in basis:
        vs |= {x ^ a for x in vs}
    return frozenset(vs)


def all_spaces(b):
    spaces = {frozenset([0])}
    for i in range(1, 1 << b):
        spaces |= {s.union(x ^ i for x in s) for s in spaces}
    return sorted(spaces, key=lambda s: (len(s), sorted(s)))


def greedy(b, errors):
    """Alon et al., Linear Hash Functions, Lemma 2.1 and Theorem 6."""
    q = 1 << b
    missing = frozenset(set(range(q))-errors)
    basis = []
    while missing:
        best = min((len(missing.intersection(y ^ a for y in missing)), a) for a in range(q))
        size, shift = best
        assert size*q <= len(missing)**2
        missing = missing.intersection(y ^ shift for y in missing)
        assert len(missing) == size
        basis.append(shift)
    assert len(span(basis)) == 1 << len(basis)
    return tuple(basis)


def fourier_cases(b):
    q = 1 << b
    cube = powers(b)
    dense = b <= 3
    rng = Random(2429+b)
    systems = []
    for r in range(b+1):
        errors = ball(b, r)
        cover = span(greedy(b, errors))
        spaces = all_spaces(b) if dense else [cover, span([1 << i for i in range(len(cover).bit_length()-1)]),
                                             span(rng.randrange(q) for _ in range(b//2)), {0}]
        for sub in spaces:
            image = {e ^ v for e in errors for v in sub}
            if cover == sub:
                assert len(image) == q
            hat = walsh([int(x in image) for x in range(q)])
            support = [a for a in range(1, q) if hat[a]]
            assert (len(support)+1)*len(sub) <= q
            assert all((a & v).bit_count() % 2 == 0 for a in support for v in sub)
            assert sum(x*x for x in hat) == q*len(image)
            systems.append((errors, sub, image, hat))
    bs = product(range(q), repeat=b) if dense else [
        [0]*b, [1 << j for j in range(b)], *[[rng.randrange(q) for _ in range(b)] for _ in range(4)]]
    checks = hard = 0
    for basis in bs:
        values = [cube[x] ^ linear(basis, x) for x in range(q)]
        counts = Counter(values)
        gold = walsh([counts[x] for x in range(q)])
        assert all(g*g <= (2 if b % 2 else 4)*q for g in gold[1:])
        for errors, sub, image, hat in systems:
            counts_q = walsh([x*y for x, y in zip(gold, hat)])
            for a, n_q in enumerate(counts_q):
                if dense or a == 0:
                    assert n_q == q*sum(x ^ a in image for x in values)
                assert n_q % q == 0
                n, m = n_q//q, len(image)
                checks += 1
                assert (n-m)**2 <= 4*q*len(errors)
                assert (n-m)**2*q*len(sub) <= 4*(q-len(sub))*m*(q-m)
                hard = max(hard, abs(n-m))
    print("field", b, "Fourier tests", checks, "max discrepancy", hard,
          "all affine maps and spaces" if dense else "sampled linear parts, all shifts")

def same_rank():
    """One error. The 7-bit Hamming code and four fixed erased coordinates."""
    b, q = 7, 128
    unit = [1 << i for i in range(7)]
    hamming = [i for i in range(q) if not linear(list(range(1, 8)), i)]
    basis = []
    for a in hamming:
        if a not in span(basis):
            basis.append(a)
    assert len(basis) == 4 and span(basis) == set(hamming)
    for vertical, count in ((basis, q), (unit[:4], q//2)):
        cols = unit+[z << b for z in vertical]
        layout = Layout(len(cols), tree(list(range(len(cols)))))
        words, hits = [], defaultdict(list)
        vals = powers(b)
        for z in range(1 << len(cols)):
            x, u = z % q, linear(vertical, z >> b)
            assert linear(cols, z) == x ^ (u << b)
            ok = (vals[x] ^ u).bit_count() <= 1
            words.append((z, 1, ok))
            if ok:
                hits[x].append(z)
        assert len(hits) == count
        free = scores(layout, cols, words)
        assert all(r[6] == 0 for r in free.values())
        ways = Counter(map(len, hits.values()))
        assert sum(f*m for f, m in ways.items()) == q
        full = [(w[0], 1, True) for w in hits.values()]
        chosen = scores(layout, cols, full)
        print("7-bit", vertical, "independent p=1/16, counts", sorted(ways.items()),
              "H(x)", round(entropy(list(map(len, hits.values()))), 8),
              "one word/x, p=1 I", round(sum(r[6] for r in chosen.values())/count, 7))
    # No vertical coordinates and the second output fixed to zero.
    assert sum(v.bit_count() <= 3 for v in vals) == q//2
    print("zero vertical, radius 3, p=1/2, H=6")


def rate():
    for s in (14, 18, 20, 32):
        b = 1 << s
        m = 2*b
        a = (4*m-1).bit_length()
        # p=1/b, r=floor(b/1000); V<=2^(12 b/1000)
        log_volume = (12*b+999)//1000
        t = (6*(2*m-3)*m*(1+2*m)*b-1).bit_length()+log_volume
        d = 20*(a+t+2)
        threshold = (b+19)//20
        lower = Fraction(b-log_volume-8-a-4*(threshold+t)-2*d, b)
        lower /= Fraction(2, 3)+Fraction(d, threshold)
        print("log b", s, "coefficient of p b", round(float(lower), 9))
        if s == 18:
            assert 0 < lower < Fraction(1, 22)
        if s >= 20:
            assert lower > Fraction(1, 22)


if __name__ == "__main__":
    for b in (3, 4):
        actual_product(b)
    for b, r in ((4, 1), (5, 2), (6, 6)):
        hidden(b, r)
    for b in range(2, 9):
        fourier_cases(b)
    same_rank()
    rate()
