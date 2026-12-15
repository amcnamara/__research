"""Exact law of affine buckets, norm comparison and actual late replies."""
from collections import Counter
from fractions import Fraction
from math import comb, hypot, isqrt
from random import Random

import numpy as np

from late_masks_on_the_public_hash_body import TripleBook
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from passive_histories_on_a_public_noise_verifier import HashBody, affine_body, parity


def transform(weights):
    a = weights.copy()
    r = 1
    while r < len(a):
        b = a.reshape(-1, 2, r)
        x, y = b[:, 0].copy(), b[:, 1].copy()
        b[:, 0], b[:, 1] = x+y, x-y
        r *= 2
    return a


def layer(book):
    p, M = book.p, book.size
    W = [book.word(j) for j in range(M)]
    universe = (1 << M)-1
    labels = [p.field.tag(x, p.t) for x in W]
    for i in range(M):
        pivot = labels[i] & -labels[i]
        assert pivot
        for j in range(i+1, M):
            if labels[j] & pivot:
                labels[j] ^= labels[i]
    # Independent answer signs on all words, because the original tags have rank M.
    alphabet = 2 << p.names
    keep = [sum((1 ^ parity(a & (2*x+1))) << i for i, x in enumerate(W))
            for a in range(alphabet)]
    assert set(Counter(keep).values()) == {4}
    alphabet = len(set(keep))
    keep = {row: keep.index(row) for row in sorted(set(keep))}
    den = 2*p.q*alphabet**(p.q-1)*2**(M-1)
    spectrum = np.zeros(1 << M, dtype=np.int64)
    per_bin = np.zeros((4, 1 << M), dtype=np.int64)
    counts = Counter({universe: 1})
    reps = {universe: ()}
    total = dead = zero = 0
    for m in range(p.q):
        assert sum(counts.values()) == alphabet**m
        # For q=8 the zero width has weight 9/16.
        w = (9 if not m else 1)*alphabet**(p.q-1-m)
        for active, times in counts.items():
            if not active:
                dead += w*times*2**(M-1)
                continue
            choice = next(i for i in sorted(range(M),
                    key=lambda i: tuple((i >> j) & 1 for j in range(4))) if active >> i & 1)
            cost = w*times*2**(M-active.bit_count())
            total += cost
            zero += (m == 0)*cost
            a = active
            while a:
                if parity(a):
                    spectrum[a] += cost
                    per_bin[choice % 4, a] += cost
                a = (a-1) & active
        if m < p.q-1:
            new = Counter()
            for active, times in counts.items():
                for row, a in keep.items():
                    nxt = active & row
                    new[nxt] += times
                    reps.setdefault(nxt, reps[active]+(a,))
            counts = new
    assert len(reps) == 308 and spectrum.sum() <= den < 2**63
    wave = transform(spectrum)
    assert abs(wave).max() == den-dead
    opt = Fraction(sum(abs(int(x)) for x in wave), len(wave)*total)
    fixed = Fraction(int(spectrum[1]), total)
    assert int(spectrum.max()) == spectrum[1]
    assert fixed == Fraction(177821059937569, 1761327446304289)
    assert Fraction(total, den) == Fraction(1761327446304289, 18014398509481984)
    print("weights", den, "forced", total, "dead", dead, "flexible", den-total-dead,
          "free at width zero", zero, "exact fixed", fixed, "best zero bits", opt, float(opt))
    assert np.array_equal(per_bin.sum(axis=0), spectrum)
    scores = np.stack([transform(v) for v in per_bin])
    scale = len(wave)*total
    best_bit = 0
    best_qubit = 0
    for i, j, k in [(1, 2, 3), (2, 1, 3), (3, 2, 1)]:
        bin_bias = Fraction(sum(map(int, abs(scores[0]+scores[i])+abs(scores[j]+scores[k]))), scale)
        # Four signed qubit states along X,-X,Z,-Z. Optimize the binary
        # observable per received mask, allowing a constant response.
        qubit = Fraction(sum(max(abs(int(v)), isqrt(int(x)**2+int(z)**2))
                              for v, x, z in zip(wave, scores[0]-scores[i],
                                                 scores[j]-scores[k], strict=True)), scale)
        best_bit = max(best_bit, bin_bias)
        best_qubit = max(best_qubit, qubit)
    bell = Fraction(sum(map(int, abs(scores).sum(axis=0))), scale)
    assert 3764038 < best_bit*10**7 < 3764039
    assert 3779291 < best_qubit*10**7 < (best_qubit+Fraction(1, total))*10**7 < 3779292
    assert 4617521 < bell*10**7 < 4617522
    print("conditioned on selection", float(best_bit), float(best_qubit),
          "four bins", float(bell))
    return reps


def one_qubit():
    # One random sign per word, two groups of eight. Encode the signed
    # direction of the chosen word (X or Z). Decode along the vote vector.
    block = np.array([1-2*((np.arange(256) >> i) & 1) for i in range(8)])
    vote = block.sum(axis=0)
    norm = np.hypot(vote[:, None], vote[None, :])
    norm[norm == 0] = 1
    X = vote[:, None]/norm
    Z = vote[None, :]/norm
    assert np.max(X*X+Z*Z) <= 1+1e-15
    gain = sum(comb(8, i)*comb(8, j)*hypot(2*i-8, 2*j-8)
               for i in range(9) for j in range(9))/2**20
    for j in range(8):
        assert abs(np.mean(block[j, :, None]*X)-gain) < 1e-13
        assert abs(np.mean(block[j, None, :]*Z)-gain) < 1e-13
    # One transmitted classical sign. Two transmitted bits choose the block too.
    for n in (8, 16):
        signs = np.array([1-2*((np.arange(1 << n) >> i) & 1) for i in range(n)])
        majority = 1-2*(signs.sum(axis=0) < 0)
        assert all((s*majority).sum() == comb(n, n//2) for s in signs)
    assert comb(16, 8)/65536 < gain < comb(8, 4)/256
    print("signed vote", comb(16, 8)/65536, "XZ qubit", gain,
          "Bell bin", comb(8, 4)/256)


def physically(book, printer, reps):
    p = book.p
    rng = Random(1762)
    report = Counter()
    sizes = Counter()
    masks = set()
    for active, rows in reps.items():
        prefix = rows+(0,)*(p.q-1-len(rows))
        h = p.history(len(rows), 4, prefix, 0, 0)
        j = book.index(h[:p.start])
        sizes[active.bit_count()] += 1
        if not active:
            assert j is None
            continue
        assert active >> j & 1
        assert j == min((i for i in range(16) if active >> i & 1),
                        key=lambda i: tuple((i >> k) & 1 for k in range(4)))
        signs = [rng.getrandbits(1) for _ in range(book.size)]
        msg = book.message(j, 2, signs)
        assert 0 <= msg < 4
        # The mask arrives after the message. Check both signs on the same hash.
        mask = rng.getrandbits(p.D)
        masks.add(mask)
        for z in range(2):
            hist = p.history(len(rows), 4, prefix, mask, z)
            arms = public_rows(printer, None, hist)
            assert all(a[p.mark:] == book.suffix for a in arms)
            full_message = book.reply(j, mask, z)
            allowed = {book.reply(i, mask, z) for i in range(book.size) if active >> i & 1}
            report[tuple(sorted(allowed))] += 1
            vote = book.majority(msg, 2, signs, mask, z)
            assert vote in (0, 1)
            word = p.complete(hist, full_message, [book.word(j)])
            assert verify(printer, hist, full_message, arms[full_message], word)
            assert not verify(printer, hist, 1-full_message, arms[1-full_message],
                              p.complete(hist, 1-full_message, [book.word(j)]))
    assert len(masks) == 307 and report[0,] == report[1,] > 0 and report[0, 1]
    print("reached", sizes, "physical", report, "verifier", p.n, len(book.suffix))


def beyond_small():
    # Test sums beyond the decoder's promised list size. The first
    # field projection can coincide across many labels and need not be a solution.
    p = HashBody(6, [])
    tags = [p.field.tag(x, p.t) for x in range(64)]
    assert len(set(x ^ y for i, x in enumerate(tags) for y in tags[:i])) == comb(64, 2)
    rng = Random(210)
    cases = missing = 0
    for row in range(128):
        W = [x for x in range(64) if not parity((2*x+1)&row) and x.bit_count() >= 2]
        if len(W) < 17:
            continue
        for _ in range(20):
            picked = rng.sample(W, 17)
            code = 0
            for x in picked:
                code ^= tags[x]
            projected = (code >> 1) & 255
            assert projected < 64 and not parity((2*projected+1)&row)
            missing += projected not in W
            cases += 1
    assert missing
    print("17-way projections", cases, "outside source", missing)


if __name__ == "__main__":
    view = HashBody(6, [])
    p = affine_body(6, [((1, 2, 3), 1), ((4, 5, 6), 0)])
    payload = public_rows(p, None, (0,)*p.prefix)[0][p.mark:]
    book = TripleBook(view, payload)
    reps = layer(book)
    one_qubit()
    physically(book, p, reps)
    beyond_small()
