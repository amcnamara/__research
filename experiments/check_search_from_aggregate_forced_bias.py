"""A misleading three-word bucket, both signs and an explicit false source."""
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random

import numpy as np

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot, verify
from one_activation_body_for_all_hashes_and_parity_masks import (
    Alphabet, HashBody, bits, parity, recover, vector_sum,
)
from one_pair_of_signed_demand_matrices_for_every_formula_size import alphabet


def tags():
    rng = Random(848)
    checked = 0
    for n in (3, 4, 5, 11, 19, 59):
        f = Alphabet(n)
        for _ in range(5):
            x = rng.randrange(1, 1 << n)
            assert f.mul(x, f.inverse[x]) == 1
        for count in range(1, 12, 2):
            if count > 1 << n:
                continue
            w = {0}
            while len(w) < count:
                w.add(rng.getrandbits(n))
            for y in (0, 1):
                in_set = sorted(x ^ y for x in w)
                z = vector_sum(f.tag(x, count) for x in in_set)
                got = f.unpack(z, count)
                assert got == in_set
                checked += 1
    print("odd sums", checked)


def walsh(values):
    a = np.array(values, dtype=np.int64)
    stride = 1
    while stride < len(a):
        b = a.reshape(-1, 2, stride)
        x, y = b[:, 0].copy(), b[:, 1].copy()
        b[:, 0], b[:, 1] = x+y, x-y
        stride *= 2
    return a


def coded(p):
    labels = [p.field.tag(x, p.t) for x in range(8)]
    U = (1, 2, 4)
    phantom = vector_sum(labels[x] for x in U)
    assert phantom == 767 and p.field.unpack(phantom, p.t) == list(U)
    assert 7 not in U and 7 == vector_sum(U)
    assert sum(vector_sum(j) == 7 for j in combinations(range(8), 3)) == 7
    assert [j for j in combinations(range(8), 3)
            if vector_sum(labels[x] for x in j) == phantom] == [U]
    # Plain triples with an opposite deterministic reply on every singleton.
    # Every other nonempty proper subset of U gets a constant answer.
    q = p.q
    buckets = [Fraction()] * 4
    for u in range(q):
        for v in range(q):
            chance = Fraction(1, 1 << (0 if v < 4 else u))
            for b in range(4):
                buckets[b] += comb(3, b)*chance**b*(1-chance)**(3-b)/q**2
    dead, single, pair, triple = buckets
    forced = single + pair/2 + triple/4
    corr = (triple/4-single)/forced
    assert sum(buckets) == 1 and corr == Fraction(7385821, 33358591)
    assert triple >= forced*(triple/(4*forced))**2
    print("all histories", dead, forced, 1-dead-forced, "signed", corr,
          "erase singleton", triple/(4*forced), "triple mass", triple)
    return labels


def physical(p, labels, false=False):
    # The sparse body is shared by all masks, history signs and trial pins.
    D = 1 << p.D
    M = 8*comb(p.n, 3)
    template = public_rows(p, None, (0,)*p.prefix)[0][p.mark:]
    locate = {p.n+slot(p.n, c): c for c in p.base}
    assert len(locate) == len(template)
    headers = []
    cuts = []
    for j, left, right in template:
        c = locate[j]
        assert 0 <= j-p.n < M and all(1 <= abs(i) <= p.n for i in c)
        headers.append(c)
        cuts.append((10*left+6*right) % 15)
    names = np.array(headers)
    indices = abs(names)-1
    changes = np.where(names > 0, 1, -1)
    cuts = np.array(cuts)
    print("names prefix raw positions active", p.n, p.prefix, M, len(template))
    report = np.zeros(4, dtype=int)
    rng = Random(107)
    checks = 0
    for take in range(8):
        # A single affine row can select every subset of {1,2,4}.
        R = ((take ^ 7) << 1,)+(0,)*(p.q-2)
        acceptable = [x for x in (1, 2, 4) if (x & take) and not false]
        for z in (0, 1):
            # Gates on all assignments for every mask in parallel.
            H = np.array([p.history(1, 4, R, mask, z) for mask in range(D)], dtype=np.int8)
            live = np.zeros((D, 2), dtype=bool)
            for trial in (0, 1):
                for x in range(8):
                    rows = [np.ones(D, dtype=np.int8)]+list(H.T)+[np.full(D, trial, dtype=np.int8)]

                    def bit(v):
                        return rows[abs(v)] ^ int(v < 0)

                    for op, *a in p.ops:
                        if op == "true":
                            val = np.ones(D, dtype=np.int8)
                        elif op == "guess":
                            val = np.full(D, bits(x, 3)[a[1]], dtype=np.int8)
                        else:
                            assert op in ("and", "xor")
                            i, j = map(bit, a)
                            val = i & j if op == "and" else i ^ j
                        rows.append(val)
                    X = np.stack(rows[1:], axis=1)
                    # Boolean domains and the first mark coordinates are checked
                    # by construction. Score the CRT residue on all active rows.
                    valid = np.ones(D, dtype=bool)
                    for t in range(3):
                        I = indices[:, t]
                        shifted = (X[:, I]-2)*changes[:, t].astype(np.int8)
                        if not t:
                            scores = shifted
                        else:
                            scores += shifted
                    valid &= ((scores+cuts.astype(np.int8)) % 15 != 0).all(axis=1)
                    assert np.array_equal(valid, np.array([
                        x in acceptable and parity(mask & labels[x]) ^ z == trial
                        for mask in range(D)]))
                    idx = rng.randrange(D)
                    address = tuple(map(int, H[idx]))
                    raw = public_rows(p, None, address)[trial]
                    assert raw[p.mark:] == template
                    full = p.complete(address, trial, [x])
                    assert np.array_equal(X[idx], full)
                    assert verify(p, address, trial, raw, full) == valid[idx]
                    live[:, trial] |= valid
                    checks += D
            for j, n in enumerate(np.bincount(live[:, 0]+2*live[:, 1], minlength=4)):
                report[j] += n
            if not acceptable:
                assert not live.any()
                continue
            hull = {vector_sum(labels[x] for x in subset)
                    for d in (1, 3) for subset in combinations(acceptable, d)}
            assert all(set(p.field.unpack(a, p.t)) <= set(acceptable) for a in hull)
            target = live[:, 0].astype(int)-live[:, 1].astype(int)
            assert np.count_nonzero(target)*len(hull) == D
            # Check every signed character, plus an arbitrary response,
            # by the Walsh transform of the forced target.
            transform = walsh(target)
            assert np.flatnonzero(transform).tolist() == sorted(hull)
            assert np.all(transform[list(hull)] == (-1)**z*(D//len(hull)))
            random = [rng.randrange(-1, 2) for _ in range(D)]
            coeff = walsh(random)[list(hull)]
            assert int(target@random)*len(hull) == (-1)**z*sum(coeff)
            assert int(target@random)**2*len(hull) <= sum(coeff**2)
    print("checked", checks, "dead/zero/one/both", *report)
    return dict(((j, b), a) for j, a, b in template)


def actual_attempt(p, labels):
    # Finite oracle control, no supplied bucket at the decoder.
    inputs = []

    def answer(history):
        def value(start, n):
            return sum(history[start+i] << i for i in range(n))
        m = value(0, 3) if value(3, 3) >= 4 else 0
        picked = [x for x in (1, 2, 4)
                  if all(parity(value(6+4*j, 4) & (2*x+1)) == 0 for j in range(m))]
        inputs.append(len(picked))
        if len(picked) != 3:
            return 1
        z = history[-1]
        return (-1)**(z ^ parity(value(p.start, p.D) & vector_sum(labels[x] for x in picked)))

    rng = Random(37)
    for _ in range(8):
        inputs.clear()
        got = recover(p, answer, .9, rng)
        assert len(set(inputs)) == 1
        assert (got is not None) == (inputs[0] == 3)
        if got is not None:
            assert p.verified(got)
        print("classical attempt", len(inputs), inputs[0], got)


if __name__ == "__main__":
    all_rows = alphabet(3)
    yes = HashBody(3, [c for i, c in enumerate(all_rows) if i not in (1, 2, 4)])
    no = HashBody(3, all_rows)
    assert yes.n == no.n
    labels = coded(yes)
    good = physical(yes, labels)
    bad = physical(no, labels, True)
    assert good.items() <= bad.items() and len(bad)-len(good) == 3
    actual_attempt(yes, labels)
    tags()
