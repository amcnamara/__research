"""Both actual activation signs, arbitrary remote addresses and ordered pairing."""
from collections import Counter
from itertools import combinations, groupby, product
from math import comb, factorial, log2, sqrt

import numpy as np

from addressing_two_signed_arms_of_the_tripartite_shift import Shift
from check_late_queries_with_an_abrupt_measured_stop import physical
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot
from opposite_slots_in_a_balanced_public_file import conditional, ordered, paired_witness
from prefix_energy_of_a_recombined_late_query import norms, read, schedule, score


def pairing():
    for r in (2, 4, 6, 8):
        c = Counter()
        for order, mask, requests in ordered(r):
            for i in requests:
                c[mask, i] += 1
        copies = (1 << (r//2-1))*factorial(r//2)**2
        assert len(c) == r*comb(r, r//2) and set(c.values()) == {copies}
        print("pairing", r, len(c), copies)

    G, y, raw = physical()
    B = G[y == 1][:, y == -1]
    fields = np.array([[v[key] for key in sorted(v)] for v in raw])
    a = paired_witness(B, (fields[y == 1], fields[y == -1]))
    assert a <= 9/sqrt(392)+1.e-12
    print("paired", B.shape, fields.shape, a)


def prints():
    host = Shift(2, 12, (0,)*7+(1,), 2)
    addresses = {a: host.n+slot(host.n, c) for c, a in host.banks.items()}
    on = [(u, u) for u in range(4)]
    off = [(u, u ^ j) for u in range(4) for j in (1, 2)]

    def encode(u, v):
        return ((16*u, 2+16*u), (48-16*v, 52-16*v), (4048, 4043))

    pairs = [tuple(encode(*a) for a in t) for t in product(on, off)]
    digits = {}
    words = 0
    counts = Counter()
    for positives in combinations(range(4), 2):
        mask = sum(1 << i for i in positives)
        # Every single-position nuisance choice, not the joint product.
        for k in range(len(pairs)):
            file = tuple(pairs[(k+5*i) % len(pairs)][::1 if i in positives else -1]
                         for i in range(4))
            assert len(set(file)) == 4
            for history in range(4):
                trials = public_rows(host, file, host.history(history))
                answers = list(host.receive(trials, history))
                assert [j for j, *_ in answers] == [int(history not in positives)]*2
                words += len(answers)
                for side in trials:
                    offsets = dict((i, t) for i, t, _ in side[host.mark:])
                    # Four queries at any address, even on a different pair.
                    for i in range(4):
                        d = [2*offsets.get(addresses[i, 0, p, 0, b, 0], 1)-1
                             for p in (0, 1) for b in (4, 5)]
                        assert np.prod(d) == (1 if i in positives else -1)
                        if k == 0:
                            assert digits.setdefault((mask, i), d) == d
                        counts[history, i] += 1
    assert set(counts.values()) == {384} and words == 1536
    print("printed", host.n, len(addresses), sum(counts.values()), words)
    return digits


def lift(digits):
    masks = sorted({mask for mask, _ in digits})
    y = np.array([[2*(mask >> i & 1)-1 for i in range(4)] for mask in masks])
    d = np.array([digits[mask, i] for mask in masks for i in range(4)])
    for rev, beta in product((False, True), (1., .001)):
        phases, ops = schedule(d, 1024, beta, reverse=rev)
        out, hist = read(np.tile([1., 0.], (len(d), 1)), phases, ops)
        signed = score(out, beta)*(-1)**rev
        assert np.allclose(signed, beta*y.ravel())
        u, v = [norms(hist)[y.ravel() == sign].mean() for sign in (-1, 1)]
        if beta == 1.:
            assert np.isclose(max(u, v), 2050) and sqrt(u*v) < 3.144
        print("both clocks", rev, beta, u, v, "ordered", sqrt(u*v), "sym", (u+v)/2)

    # A retained pure state depends on ALL four labels. The conditional
    # entropy calculation includes every labeling and all ordered matchings.
    angle = y@np.array([.08, -.12, .14, -.15])+.2*y[:, 0]*y[:, 3]
    state = np.column_stack((np.cos(angle), np.sin(angle)))
    phases, ops = schedule(d, 4, .7)
    out, hist = read(np.repeat(state, 4, axis=0), phases, ops)
    signed = score(out, .7).reshape(6, 4)*y
    advice = dict(zip(masks, zip(state, signed, norms(hist).reshape(6, 4))))
    base = conditional(advice, range(4))
    parts = []
    for order, gen in groupby(ordered(4), key=lambda t: t[0]):
        data = {mask: advice[mask] for _, mask, _ in gen}
        parts.append(conditional(data, order[::2]))
    avg = np.mean(parts, axis=0)
    assert np.allclose(avg[1:], base[1:]) and avg[0] < base[0]
    assert np.mean(np.sqrt(np.prod(np.array(parts)[:, 2:], axis=1))) < sqrt(base[2]*base[3])
    print("memory", base, "conditional", avg)
    for r in (4, 16, 256, 4096):
        charge = r-log2(comb(r, r//2))
        print("entropy deficit", r, charge, "repeated", 1/r)


def masks():
    # Repetition code on a 2 by 2 array. A mask relates each sign to
    # its message. Only half the masks occur, and a mask leaves just
    # one global sign choice for the four messages.
    hits = Counter()
    messages = {}
    view = [Counter(), Counter()]
    for m in range(16):
        for lines in product((0, 1), repeat=4):
            signs = [(lines[j] ^ i, lines[2+i] ^ j)
                     for i, j in product((0, 1), repeat=2)]
            d = tuple(y ^ (m >> h & 1) for h, row in enumerate(signs) for y in row)
            hits[d] += 1
            messages.setdefault(d, set()).add(m)
            for h, row in enumerate(signs):
                view[m >> h & 1][h, *row] += 1
    assert set(hits.values()) == {2} and len(hits) == 128
    assert all(a ^ b == 15 for a, b in messages.values())
    assert view[0] == view[1] and set(view[0].values()) == {32}
    assert len(view[0]) == 16
    # Relative entropy of the complete classical data vs uniformly
    # independent masks and messages equals four bits.
    assert sum(hits.values()) == 256
    divergence = log2((256*16)/sum(hits.values()))
    assert divergence == 1+log2(16/2) == 4
    print("masked", len(hits), "reference masks", 256, "deficit", divergence)


if __name__ == "__main__":
    pairing()
    lift(prints())
    masks()
