"""A conditional public pair algorithm given a noisy dense support.

The optional erasures in the binary prediction have cost one. Fixed bits
have cost zero or two. The generator receives neither the true support
nor any short representative of either syndrome.
"""

from random import Random
import numpy as np

from check_both_verified_words_at_one_more_wrong_prism_chain import (
    packet, dense_word, image, half, raw_components)
from verifying_a_public_pair_without_a_supplied_lift import verify_pair


def corrected_pair(model, decoder, sigma, received, *, stats=None):
    """List-decode the dense prediction first. Recheck each normalized shift."""
    if len(received) != model.c.size or len(sigma) != model.size:
        raise ValueError("a prediction per dense index and a bit per row")
    if any(v not in (0, 1, None) for v in received) or any(v not in (0, 1) for v in sigma):
        raise ValueError("expected bits with optional prediction erasures")

    def syndrome(word):
        return bytearray(word[i] ^ word[j] ^ word[k] for i, j, k in model.rows())

    sigma = bytes(int(v) for v in sigma)
    seen = set()
    incoming = tuple(None if v is None else int(v) for v in received)
    for table in decoder.candidates(incoming):
        if table in seen:
            continue
        seen.add(table)
        if stats is not None:
            stats.append([len(seen)])
        dense = decoder.encode(table)
        # All re-encodings obey the final-form triples and vanish on 0.
        packed = int.from_bytes(np.packbits(dense, bitorder='little'), 'little')
        d = model.lift(packed)
        if syndrome(d) != sigma:
            continue
        guess = {i for i, v in enumerate(dense) if v}
        x = half(model, guess)
        if stats is not None:
            stats[-1].append(len(guess))
        if x.sum() > model.t or (x ^ np.frombuffer(d, dtype=np.uint8)).sum() > model.t:
            continue
        s = syndrome(x)
        ok, u, v = verify_pair(model, decoder, sigma, s)
        if stats is not None:
            stats[-1].extend((u, v))
        if ok:
            return s, u, v
    return None


def challenge():
    a, f, m, R = packet()
    den = a.encode(a.outer.words[1, 2])
    z = dense_word(m, den)
    heavy = dense_word(m, a.encode(a.outer.words[2, 3]))
    assert not image(R, z).any()
    raw_components(m, R, z, heavy)
    D = a.encode(a.outer.words[3, 3])
    S = {j for j, v in enumerate(D) if v}
    T = {j for j, v in enumerate(den) if v}
    d = dense_word(m, D)
    sigma = image(R, d)
    assert len(S) == 1056 and len(T ^ S) == 1440
    assert d[m.marker] == 1 and z[m.marker] == 1 and (d ^ z).sum() == 2*m.t+2
    assert not (d ^ z)[2*m.c.unpadded:m.fixed].any() and not (d ^ z)[m.finish:].any()
    X = half(m, S)
    truth = image(R, X)
    assert sigma.any() and truth.any()
    for malformed in (D[:-1], (2,)+D[1:]):
        try:
            corrected_pair(m, f, sigma, malformed)
        except ValueError:
            continue
        raise AssertionError('invalid input accepted')
    assert (int(X.sum()), int((X ^ d).sum())) == (270336, 306242)
    rng = Random(790)
    target = {i for t in m.triples for i in t}
    for missing in (False, True):
        positions = sorted(S if missing else target-(S | T))
        G = S ^ set(rng.sample(positions, 400))
        pred = tuple(int(j in G) for j in range(len(D)))
        x = half(m, G)
        y = x ^ d
        assert x.sum() <= m.t and min(y.sum(), (y ^ z).sum()) > m.t
        print("unrepaired", missing, int(x.sum()), int(y.sum()), int((y ^ z).sum()))
        log = []
        result = corrected_pair(m, f, bytearray(sigma), pred, stats=log)
        print("corrected", missing, log)
        assert result is not None and log[-1][1] == 1056
        s, l, r = result
        assert bytes(s) == bytes(truth) and l[0] ^ r[0] == 1
        assert l[1] == r[1] == "verified"
        assert np.array_equal(image(R, X ^ d), sigma ^ truth)
    log = []
    result = corrected_pair(m, f, bytearray(image(R, heavy)), a.encode(a.outer.words[2, 3]), stats=log)
    print("exact heavy prediction", log, result)
    assert result is None and any(row[1:] == [1440] for row in log)


if __name__ == "__main__":
    challenge()
