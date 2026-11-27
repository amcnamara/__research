"""Exact fault-record and marked-weight checks for feed-forward occurrence routing."""

from collections import Counter
from fractions import Fraction
from itertools import product


def loss(a, b, c):
    return (a + b + c - 1) ** 2


def swap_loss(a, b, bits):
    c, d, e, *private = bits
    total = 0
    for j, (x, y, z) in enumerate(((a, b, c), (b, c, d), (a, c, e))):
        p, q, r = private[3*j:3*j+3]
        total += loss(x, p, q) + loss(y, q, r) + loss(z, r, p)
    return total


def weight(histogram, reward):
    return sum((Fraction(count, reward**ell) for ell, count in histogram.items()),
               Fraction(0))


def routed_controls(base):
    reward = base**4
    tested = sharp = 0
    for a, b in product(range(2), repeat=2):
        by_payload = {}
        honest = []
        for payload, bits in enumerate(product(range(2), repeat=12)):
            c, d, e = bits[:3]
            ell = swap_loss(a, b, bits)
            by_payload[payload] = (ell, d, e)
            if not ell:
                honest.append(payload)
                assert (d, e) == (a, b)
        assert len(honest) == 1
        for p, q, r, t in product(range(2), repeat=4):
            h = int(a+p+q != 1) + int(b+r+t != 1)
            seen = set()
            histogram = Counter()
            for payload, (ell0, d, e) in by_payload.items():
                ell1, ell2 = loss(d,p,q), loss(e,r,t)
                bad = (ell0 > 0, ell1 > 0, ell2 > 0)
                ell = ell0 + ell1 + ell2
                s = sum(bad)
                record = (bad, payload if bad[0] else None)
                assert record not in seen
                seen.add(record)
                # Terminal disks are single native rows and have no private bits.
                recovered = record[1] if bad[0] else honest[0]
                assert recovered == payload
                assert h <= 2*s and s <= ell and h + 2*s <= 4*ell
                sharp += (s == ell == 1 and h == 2)
                histogram[ell] += 1
                tested += 1
            # Majorize by choosing each bad disk and recording its payload.
            upper = (Fraction(1, base**h) * (1 + Fraction(4096, base**2))
                     * (1 + Fraction(1, base**2))**2)
            assert weight(histogram, reward) <= upper
    assert sharp
    return tested, sharp


def implication_hist(a, b):
    # a <= b. n=1-b and a+s=b, with a genuine three-row private zero pin.
    hist = Counter()
    for n,s,z,p,w,y in product(range(2), repeat=6):
        hist[loss(n,b,z) + loss(n,a,s) + loss(p,z,w)
             + loss(p,w,y) + loss(p,y,z)] += 1
    assert hist[0] == int(a <= b) and sum(hist.values()) == 64
    return hist


def exclusion_hist(a, b):
    hist = Counter(loss(a,b,s) for s in range(2))
    assert hist[0] == int(a+b <= 1) and sum(hist.values()) == 2
    return hist


def marked_controls(base, reps=3, padding=3):
    # For YES impose x <= g, g <= x, and y_i <= g.
    # For NO additionally forbid g=x=1. Repeat all terminals with fresh
    # private bits and the same logical inputs.
    lookup = {}
    for name, build in (('imp', implication_hist), ('exc', exclusion_hist)):
        for a,b in product(range(2), repeat=2):
            hist = build(a,b)
            lookup[name,a,b] = hist[0], weight(hist, base**4), sum(hist.values())
    result = []
    for is_no in (False, True):
        total = [Fraction(0), Fraction(0)]
        honest = [0, 0]
        for bits in product(range(2), repeat=2+padding):
            g,x,*ys = bits
            records = [('imp',x,g), ('imp',g,x)]
            records.extend(('imp',y,g) for y in ys)
            if is_no:
                records.append(('exc',g,x))
            h = 0
            product_weight = Fraction(1)
            multiplicity_bound = Fraction(1)
            for record in records:
                ok, z, size = lookup[record]
                h += reps*(1-ok)
                product_weight *= z**reps
                multiplicity_bound *= (1+Fraction(size,base**2))**reps
            assert product_weight <= multiplicity_bound/base**h
            total[g] += product_weight
            honest[g] += (h == 0)
        assert honest == [1, 0 if is_no else 2**padding]
        mark = total[1] / sum(total)
        assert 1 <= total[0] < Fraction(101,100)
        if is_no:
            assert mark < Fraction(1,100)
        else:
            assert mark > Fraction(7,8)
        result.append((honest, mark))
    return result


if __name__ == '__main__':
    tested, sharp = routed_controls(128)
    print(f'Physical swap and two terminal rows: {tested:,} exact words, '
          f'{sharp} with h=2 and s=ell=1; all records injective')
    for case, (counts, prob) in zip(('YES','NO'), marked_controls(128)):
        print(f'Guarded {case}, three repeats and three padding bits: '
              f'honest counts {counts}, finite marked probability {float(prob):.12g}')
