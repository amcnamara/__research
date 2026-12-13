"""Integer layout checks for all three field-size comparisons.

The regular printer is enormous. Work directly with zero-based chain
indices, the first true field row and actual label polynomials. Synthetic
rate controls create admissible competing block sizes on either side.
"""

from collections import Counter
from functools import cache
from itertools import islice

from check_inner_product_in_one_marked_regular_prism_coordinate import small_layout
from moving_a_ternary_charge_past_a_prescribed_cubic_probe import ChargeTorus
from regular_three_check_amplification_of_binary_tensor_triples import field_triples


def rotate(x):
    y = 0
    for i in range(0, x.bit_length(), 2):
        a, b = (x >> i) & 1, (x >> (i+1)) & 1
        y |= (b | ((a ^ b) << 1)) << i
    return y


@cache
def ordinal(q, f):
    m = min(f, rotate(f), rotate(rotate(f)))
    reps = [i for i in range(1, m+1) if i < min(rotate(i), rotate(rotate(i)))]
    return len(reps)-1, (m, rotate(m), rotate(rotate(m))).index(f)


def placement(q, d, k, f, last):
    # First evaluation 0 at form f. Second index 1. Third index last.
    j, port = ordinal(q, f)
    return d+3*k*(j*q**5+q*q+last)+port


def layout_checks(q):
    b = q**6
    assert q >= 64 and (q & (q-1)) == 0 and q.bit_length() % 2
    f = q//16+1
    assert (rotate(f), rotate(rotate(f))) == (2*f, 3*f)
    j, port = ordinal(q, f)
    assert 3*j == q//16+2 and port == 0
    # At the true address cut S, the last free pair forbids an earlier
    # start. Look at maximum and minimum surviving offsets per block size.
    counts = Counter()
    for d in (75*b, 75*b+1, 96*b, 96*b*4096, 96*b*4096**4):
        k = (128*d+b-1)//b
        n = k*b+8*d
        assert d <= n//136 < d+b//136+1
        assert 136*(n//136-d) < b
        starts = [placement(q, d, k, f, c) for c in range(3)]
        assert starts[0] > n//136 and starts[-1] < n//2
        assert all(y-x == 3*k for x, y in zip(starts, starts[1:]))
        assert [(c & 1)*(f & 1) for c in range(3)] == [0, 1, 0]
        # Include the separate small Hadamard chart. The two extreme k'
        # values suffice for the range bounds used in the proof.
        small = [(64, 4)]+[(4**(6*i), 4**i) for i in range(3, q.bit_length()//2)]
        for alt, forms in small:
            first = (128*n+136*alt-1)//(136*alt)
            last = k*b//alt
            assert last >= first > 2*k
            for t in (first, last):
                h = (n-t*alt)//8
                assert n == t*alt+8*h and d <= h <= n//136
                assert h+t*(alt-alt//forms) > n//2
                cells = [((x-h)//(3*t), (x-h) % 3) for x in starts]
                assert cells[0] == cells[1] or cells[1] == cells[2]
                counts['smaller endpoints'] += 1

        first = placement(q, d, k, 1, 1)
        assert first == d+3*k*(q*q+1)
        ratio = 4
        while ratio**6 <= k//2:
            w = ratio**6
            if k % w == 0:
                big = q*ratio
                t = k//w
                index, bit = divmod(first-d, 3*t)
                assert bit == 0 and index == w*(q*q+1)
                assert 3*(index+1) <= big**6-big**5
                z, form = divmod(index % (big*big), big)
                assert (z, form) == divmod(w % (big*big), big)
                assert form == 0 or z == 0 and form % 2 == 0
                counts['larger zero form' if form == 0 else 'larger even form'] += 1
            ratio *= 4
    return counts


def mul(a, b, modulus):
    out = 0
    top = 1 << (modulus.bit_length()-1)
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & top:
            a ^= modulus
    return out


def at(power, x, modulus):
    acc = 1
    while power:
        if power & 1:
            acc = mul(acc, x, modulus)
        x = mul(x, x, modulus)
        power >>= 1
    return acc


def check_modulus(sign):
    p = ChargeTorus(10, sign, 32)
    q = 4
    while q < 64*len(p.names):
        q *= 4
    m = q.bit_length()-1
    modulus = q+3
    # This is the binary modulus already tested on the 23-color instance.
    assert m == 22 and q == 4194304 and at(q, 2, modulus) == 2
    for ell in (2, 11):
        a, b = modulus, at(1 << (m//ell), 2, modulus) ^ 2
        while b:
            while a.bit_length() >= b.bit_length():
                a ^= b << (a.bit_length()-b.bit_length())
            a, b = b, a
        assert a == 1
    pivots = {}
    for var, row in p.flips:
        a, b = 2*(var-1), 2*p.n+7*row
        sector = {1: 1, 3: 0}
        locations = []
        for bit in (0, 1):
            loc, = [j for j in range(b, b+7) if p.names[j] == sector | {var: bit}]
            locations.extend((a+bit, loc))
        values = []
        for x in (2, 4):
            val = 0
            for j in locations:
                val ^= at(j, x, modulus)
            values.append(val)
        u, v = values
        assert mul(u, u, modulus) == v
        while u:
            t = u.bit_length()
            if t not in pivots:
                pivots[t] = u, v
                break
            i, j = pivots[t]
            u, v = u ^ i, v ^ j
        if not u:
            assert not v
    assert len(pivots) == m
    # A single binary combination now forces the lower modulus bits.
    u, v = 1 << (m//2), 0
    while u:
        i, j = pivots[u.bit_length()]
        u, v = u ^ i, v ^ j
    assert v == modulus-q
    print("sign, field degree, full rank, forced binary modulus", sign, m, len(pivots), q+v)


def test():
    m, _ = small_layout()
    pair = (m.fixed-2, m.fixed-1)
    taps = [r for r in m.rows() if pair[0] in r or pair[1] in r]
    assert len(taps) == 3 and all(r[1:] == pair for r in taps)
    q = 64
    row = next(islice(field_triples(q), q*q+1, None))
    assert row == tuple(x*q**4+q*q+1 for x in (1, 2, 3))
    counts = Counter()
    for i in range(3, 12):
        counts.update(layout_checks(4**i))
    print("last free pair, first orbit, competing rate checks", pair, row, counts)
    assert all(counts[key] > 0 for key in
               ('smaller endpoints', 'larger zero form', 'larger even form'))
    check_modulus(0)
    check_modulus(1)


if __name__ == '__main__':
    test()
