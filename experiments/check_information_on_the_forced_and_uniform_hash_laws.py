"""Compare tied masks, noncommuting small signals, and unflagged answers."""
from math import log

import numpy as np

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from passive_histories_on_a_public_noise_verifier import affine_body, parity
from relative_weights_in_a_retained_hash import (
    forced, holevo, least, populations, qubit, signed_source,
)

def signed_control(book, W):
    p = affine_body(6, [((1, 2, 3), 1), ((4, 5, 6), 0)])
    seen = set()
    for rows in ((), (1,), (2, 4, 16), (2, 4, 16, 32), (3, 5, 17, 33)):
        active = [j for j, x in enumerate(W) if all(not parity((2*x+1)&a) for a in rows)]
        s = sum(1 << j for j in active)
        for mask in (0, 2, 32, 1967):
            for z in (0, 1):
                h = p.history(len(rows), 4, rows+(0,)*(7-len(rows)), mask, z)
                arms = public_rows(p, None, h)
                assert arms[0][p.mark:] == arms[1][p.mark:] == book.suffix
                picked = book.index(h[:p.start])
                assert picked == (least(s) if s else None)
                if not active:
                    seen.add("dead")
                    continue
                allowed = {book.reply(j, mask, z) for j in active}
                seen.add("both" if len(allowed) == 2 else str(next(iter(allowed))))
                for j in (active[0], active[-1]):
                    b = book.reply(j, mask, z)
                    assert verify(p, h, b, arms[b], book.p.complete(h, b, [W[j]]))
                    assert not verify(p, h, 1-b, arms[1-b], book.p.complete(h, 1-b, [W[j]]))
    assert seen == {"0", "1", "both", "dead"}
    print("public controls", sorted(seen))


def check():
    book, W = signed_source()
    signed_control(book, W)
    S, P, Q, p = populations(book, W)
    J = np.array(list(map(least, S)))
    assert S[0] == 0 and J[0] == 16 and not Q[0]
    axes = np.array([(1, 0), (-1, 0), (0, 1), (0, -1)]*4+[(0, 0)])
    chosen = axes[J]
    mass = np.zeros((3, 65536))
    for w, s, v in zip(P, S, chosen, strict=True):
        mass += np.outer([1, *v], forced(s))*w
    wave, x, z = mass/p
    tie = wave == 0
    assert tie.sum() == 12870
    r = np.hypot(x, z)
    slope = (r*tie).mean()
    base = abs(wave).mean()
    assert abs(base-545236652350279/1761327446304289) < 1e-14
    print("source", book.p.n, len(book.suffix), "free", base,
          "ties", tie.sum(), "gain on ties", slope)

    # Noncommuting memory. Independent-state second moment computed on the
    # same observable Y, including both interference terms.
    starts = []
    for t in (1., 1/128, 1/256):
        states = t*chosen
        i0, i1 = qubit(P, states), qubit(Q, states)
        live = abs(wave) < t*r
        signed = np.sign(wave)*(~live)
        norm = np.where(live, r, 1)
        measurement = np.array([signed, live*x/norm, live*z/norm])
        block = np.zeros((len(S), 3))
        for i, s in enumerate(S[1:], 1):
            target = forced(s)
            block[i] = measurement @ target / np.count_nonzero(target)
        scalar, vector = block[:, 0], block[:, 1:]
        bias = Q @ (scalar+(vector*states).sum(axis=1))
        mean = Q @ states
        independent = Q @ (scalar+vector @ mean)
        V = Q @ (scalar**2+(vector**2).sum(axis=1)+2*scalar*(vector @ mean))
        assert independent <= base+1e-12
        assert abs(bias-np.maximum(abs(wave), t*r).mean()) < 2e-14
        assert i0 >= p*i1 and bias > base
        d = bias-base
        price = ((V+d)*log(1+d/V)-d)/log(2)
        assert price <= i1+1e-14 and price > 0
        if t != 1:
            assert abs(d-t*slope) < 3e-14
        print("XZ", t, "gain", d, "information uniform and forced", i0, i1,
              "independent variance bound input", V, "price", price)
        starts.append((d, i0, i1))
    for bit in (1, 2):
        assert 3.99 < starts[1][bit]/starts[2][bit] < 4.01

    # A revealed selected word or an independently substituted false index.
    direct = np.eye(17)[J]
    random = np.full((len(S), 16), 1/16)
    mixed = np.array([[bool(s & (1 << i)) for i in range(16)] for s in S], dtype=float)
    mixed[0, :] = 1/16
    mixed /= mixed.sum(axis=1, keepdims=True)
    # On a forced question a random word's average correlation is the fraction
    # of the words in this bucket, since all sixteen tag signs are independent.
    size = np.array([s.bit_count() for s in S])
    print("exact flagged", holevo(P, direct), holevo(Q, direct))
    for t in (1, 1/8, 1/128):
        for scope in ("all", "one", "live-small"):
            reveal = t*(np.ones_like(size) if scope == "all" else
                        (size == 1) if scope == "one" else (size <= 2))
            states = (1-reveal[:, None])*random+reveal[:, None]*mixed
            a = Q @ (reveal+(1-reveal)*size/16)
            i0, i1 = holevo(P, states), holevo(Q, states)
            assert i0 >= p*i1-1e-12
            print("fake", scope, t, "bias", a, "information uniform and forced", i0, i1)
            if t == 1 and scope == "all":
                assert abs(a-1) < 1e-12 and abs(holevo(P, mixed)-P @ np.where(
                    size == 0, 0., np.log2(16/np.maximum(1, size)))) < 2e-13
        # Independent flag, then the selected index exactly on disclosure.
        exact = np.hstack([np.full((len(S), 1), 1-t), t*direct])
        for population in (P, Q):
            assert abs(holevo(population, exact)-t*holevo(population, direct)) < 1e-12
        print("flagged", t, "including best free reply", t+(1-t)*base)

    # At fixed linear part, all live affine RHS labels distinguish each other.
    # The rank over the four free parameters has the exact transition below.
    rank = np.array([1., 0., 0., 0., 0.])
    lower0 = lower1 = 0.
    for m in range(8):
        mass = (9 if m == 0 else 1)/16
        for k, prob in enumerate(rank):
            live = mass*prob*2.**(k-m)
            lower0 += live*k
            lower1 += live*k*2.**(1-2**(4-k))/p
        dep = 2.**(np.arange(5)-4)
        rank = rank*dep+np.roll(rank*(1-dep), 1)
    for prior, low in ((P, lower0), (Q, lower1)):
        assert abs(low-holevo(prior, mixed)) < 2e-14
    print("exact optima", lower0, lower1)


if __name__ == "__main__":
    check()
