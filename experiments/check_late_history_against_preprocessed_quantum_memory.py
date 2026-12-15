"""Finite signed layouts and ordered response products for late histories."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, log, log2

from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    Stage, decode, public_rows, slot, verify,
)
from selecting_a_late_history_on_one_public_activation_body import Late, memory_rate


def arm(x, b):
    # Four conjunctions, each a comparison with one string of parity b.
    targets = [t for t in range(8) if t.bit_count() % 2 == b]
    return sum((7 ^ x ^ t) << (3*i) for i, t in enumerate(targets))


def check_layout():
    # Unchecked multiplication reserves 8*3 slots and would use stride 32.
    odd = Late([Stage(5, 3, 2, 1, ())], 1)
    assert (odd.width, odd.stride) == (15, 16)
    sparse = odd.pack([(7 << 12, 0), (0, 7 << 12)], pads=3)
    for i in (0, 1):
        h = odd.history(i)
        assert tuple(odd.receive(h, public_rows(odd, sparse, h))) == (i,)
    layout = Late([Stage(4, 3, 2, 1, ())], 2)
    assert (layout.n, layout.stride, len(layout.banks)) == (398, 16, 768)
    addresses = {}
    for c, key in layout.banks.items():
        addresses.setdefault(key, []).append(layout.n+slot(layout.n, c))
    assert set(map(len, addresses.values())) == {3}
    requests = Counter()
    checks = 0
    for x0, control in product(range(8), range(4)):
        xs = (x0, (x0+5) % 8, (x0+6) % 8, 0)
        pairs = [(arm(x, 0), arm(x, 1)) for x in xs]
        pairs[-1] = (arm(0, 0) * (control & 1), arm(1, 1) * (control >> 1))
        rows = layout.pack(pairs, pads=3)
        body = None
        for i in range(4):
            h = layout.history(i)
            trials = public_rows(layout, rows, h)
            assert decode(layout, trials, h) == rows
            if body is None:
                body = trials[0][layout.mark:]
            assert trials[0][layout.mark:] == trials[1][layout.mark:] == body
            answer = layout.receive(h, trials)
            requests[tuple(answer)] += 1
            if i == 3:
                assert sum(1 << b for b in answer) == control
            else:
                assert tuple(answer) == (xs[i].bit_count() & 1,)
            for b, word in answer.items():
                assert verify(layout, h, b, trials[b], word)
                j = (i+1) % 4
                assert not verify(layout, layout.history(j), b,
                                  public_rows(layout, rows, layout.history(j))[b], word)
                checks += 1
            if i < 3:
                # First group of arm zero compares against 000.
                table = {p: t for p, t, _ in body}
                for k in range(3):
                    actual = {table.get(p, 1) for p in addresses[0, 0, 16*i+k]}
                    assert actual == {1 ^ (xs[i] >> k & 1)}
    assert checks == 128
    print("signed", layout.n, len(layout.base), len(layout.banks), requests, checks)

    # Store answer XOR independent random pad. One ordinary ternary read suffices.
    histogram = Counter()
    pad_position = addresses[0, 0, 12][0]
    for pad, x in product(range(2), range(8)):
        rows = layout.pack([(arm(x, 0), arm(x, 1))]*4, pads=pad)
        h = layout.history(0)
        trials = public_rows(layout, rows, h)
        b, = layout.receive(h, trials)
        msg = b ^ pad
        table = {i: t for i, t, _ in trials[1][layout.mark:]}
        leak = table.get(pad_position, 1)
        assert leak == pad and msg ^ leak == b
        histogram[b, msg] += 1
    assert len(histogram) == 4 and set(histogram.values()) == {4}
    print("one pad read", pad_position, histogram)


def mul(a, b):
    i, j, k, l = a
    x, y, z, w = b
    return (i*x+j*z, i*y+j*w, k*x+l*z, k*y+l*w)


def scale(c, a):
    return tuple(c*t for t in a)


def ordered():
    identity, phase_x, phase_z = (1, 0, 0, 1), (0, 1, 1, 0), (1, 0, 0, -1)
    zero = scale(0, identity)
    means = {}
    for x, z in product(range(8), (-1, 1)):
        y = (-1)**x.bit_count()
        # The state is one qubit. Read addresses of the FIRST request in both.
        signed = (scale(y*(-1)**(x & 3).bit_count(), phase_x),
                  scale(z, phase_z if x & 4 else phase_x))
        prev = {(): identity}
        for _ in range(8):
            prev = {w+(i,): mul(p, signed[i]) for w, p in prev.items() for i in (0, 1)}
            for w, p in prev.items():
                means[w] = tuple(a+b for a, b in zip(means.get(w, zero), p, strict=True))
    assert means[1, 0, 1] == scale(16, phase_x)
    assert means[0, 1, 1] == means[1, 1, 0] == zero
    for w, v in means.items():
        odd = sum(w.count(i) % 2 for i in (0, 1))
        if 3*odd > 2*len(w):
            assert v == zero
    print("orders", len(means), sum(v != zero for v in means.values()))

def ordered_counts():
    """Price clean odd coordinates on each ordered monomial without commuting."""
    r, degree, probes = 6, 11, 1
    denom = 2**degree
    delta = Fraction(1, 64)
    # Price uses b = 2^degree so b^(2T/D) = 4 exactly.
    counts = Counter({0: 1})
    tested = 0
    for j in range(19):
        assert sum(counts.values()) == r**j
        for mask, count in counts.items():
            o = mask.bit_count()
            # Number of words with this exact odd set, independently by Fourier.
            total = sum((-1)**(a & mask).bit_count() * (r-2*a.bit_count())**j
                        for a in range(1 << r))
            assert count * 2**r == total
            paid = sum(comb(o, k) * delta**(o-k) for k in range(o+1)
                       if degree*k <= 2*probes*j)
            assert paid <= 4**j * (delta + Fraction(1, denom))**o
            tested += 1
        nxt = Counter()
        for mask, n in counts.items():
            for i in range(r):
                nxt[mask ^ (1 << i)] += n
        counts = nxt
    print("ordered masks", tested)


def covering(n, radius):
    """Uniform greedy covering, using only the public block length and radius."""
    pool = range(1 << n)
    todo = set(pool)
    balls = [{x for x in pool if (x ^ c).bit_count() <= radius} for c in pool]
    book = []
    while todo:
        c = max(pool, key=lambda z: len(todo & balls[z]))
        book.append(c)
        todo.difference_update(balls[c])
    table = [min(book, key=lambda c: (c ^ x).bit_count()) for x in pool]
    assert all((x ^ table[x]).bit_count() <= radius for x in pool)
    return book, table


def rates():
    p = 2/3
    target = 1 + p*log2(p) + (1-p)*log2(1-p)
    trial = [memory_rate(p, 1, d, 1/d, log(2)/2, d**0.5)
             for d in (10**4, 10**8, 10**12)]
    assert 0 < trial[0] < trial[1] < trial[2] < target
    print("rate", *trial, target)
    n = 8
    book, table = covering(n, 2)
    # Each fixed input after a shared uniform random mask is uniform on transformed
    # inputs. Independently rotating the queried position spreads its loss.
    losses = []
    for j in range(n):
        losses.append(sum((x ^ c) >> ((j+shift) % n) & 1
                          for x, c in enumerate(table) for shift in range(n)))
    assert len(set(losses)) == 1 and losses[0] <= 2*(1 << n)
    print("book", n, len(book), Fraction(losses[0], n << n))


if __name__ == "__main__":
    check_layout()
    ordered()
    ordered_counts()
    rates()
