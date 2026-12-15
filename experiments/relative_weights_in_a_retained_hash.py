"""Two laws on the signed public tests, keeping the inputs before a late mask."""
from collections import Counter
from math import log2

import numpy as np

from late_masks_on_the_public_hash_body import TripleBook
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows
from passive_histories_on_a_public_noise_verifier import HashBody, affine_body, parity


def signed_source():
    p = affine_body(6, [((1, 2, 3), 1), ((4, 5, 6), 0)])
    blank = HashBody(6, [])
    body = public_rows(p, None, (0,)*p.prefix)[0][p.mark:]
    book = TripleBook(blank, body)
    W = [book.word(j) for j in range(book.size)]
    # Uniform masks induce all fair sign patterns independently.
    tags = [p.field.tag(x, p.t) for x in W]
    for i, a in enumerate(tags):
        assert a
        for j in range(i+1, len(tags)):
            if tags[j] & (a & -a):
                tags[j] ^= a
    return book, W


def populations(book, W):
    n = len(W)
    assert n == 16 and book.p.q == 8
    keep = [sum((1 ^ parity(a & (2*x+1))) << i for i, x in enumerate(W))
            for a in range(128)]
    assert set(Counter(keep).values()) == {4}
    q = book.p.q
    counts = Counter({(1 << n)-1: 1})
    law = Counter()
    for m in range(q):
        assert sum(counts.values()) == 32**m
        for s, freq in counts.items():
            law[s] += (9 if m == 0 else 1)*freq*32**(7-m)
        if m < q-1:
            update = Counter()
            for s, count in counts.items():
                for subset in set(keep):
                    update[s & subset] += count
            counts = update
    assert sum(law.values()) == 2**39 and len(law) == 308
    S = sorted(law)
    den = 2**54
    un = np.array([law[s] << 15 for s in S], dtype=np.int64)
    fo = np.array([0 if not s else law[s] << (16-s.bit_count()) for s in S],
                  dtype=np.int64)
    total = int(fo.sum())
    assert total == 1761327446304289
    return S, un/den, fo/total, total/den


def entropy(law):
    return -sum(float(v)*log2(v) for v in law if v > 0)


def holevo(P, states):
    """Rows of states are probability vectors on a common alphabet."""
    return entropy(P @ states) - sum(p*entropy(v) for p, v in zip(P, states, strict=True))


def qubit(P, states):
    """Rows of states are Bloch coordinates in the XZ plane."""
    def entropy_at(r):
        a = (1+min(1., np.linalg.norm(r)))/2
        return entropy([a, 1-a])
    return entropy_at(P @ states) - sum(p*entropy_at(v) for p, v in zip(P, states, strict=True))


def forced(s):
    """Signed, corrected target. Zero means dead or flexible."""
    v = np.arange(65536) & s
    return (v == 0).astype(np.int8)-(v == s).astype(np.int8)


def least(s):
    if not s:
        return 16
    return min((i for i in range(16) if (s >> i) & 1),
               key=lambda i: tuple((i >> k) & 1 for k in range(4)))
