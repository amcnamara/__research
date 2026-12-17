"""One literal changes between two live signed inputs. Verify both readings.

This finite control uses a pinned T and a public random switch. It prices
a *wrong* synthetic comparison. The much longer randomly shared T and
its every-prefix steering test live in moving_one_protected_tag_between_public_reprints.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    H, X, chord, circuit, high, make_source, parity, rename, relabel, satisfied,
)
from reading_a_free_suffix_after_the_hidden_odd_powers import B, PAD, product_gate, ternary

T = 9 + B
SWITCH = T+2
U = T+3
PADS = (PAD-1, PAD)
CHANGES = [chord(high(H, x)) for x in X]


def source(t=0, g=0):
    old = t | (g << 2) | ((t*g) << 3)
    clauses, true, z, used = make_source(old)
    assert used < min(PADS)
    for name in (T, SWITCH, U):
        for c in ternary(((1 if true >> (name-1) & 1 else -1)*name,), PAD):
            clauses.remove(c)
    clauses.append(((2*t-1)*T, *PADS))
    clauses.append(((2*g-1)*SWITCH, *PADS))
    clauses.extend(product_gate(U, T, SWITCH, PAD))
    assert satisfied(clauses, true, true) and true & 63 == X[z & 7]
    return clauses, true, z, used


def masks():
    # Predict (-1)^bit2 at the proposed high root, attenuated by guessing
    # the right index. These masks refer to the public generator's groups.
    for j, c in enumerate(CHANGES):
        for r in range(256):
            yield r ^ ((c & -c) if parity(r & c) != (j >> 2) else 0)


def mean(change, tag):
    # The two-name correction is AND(tag, diagonal[i]) for uniform i.
    w = sum(1 - 2*parity(a & change) for a in masks())
    u = sum(1 - 2*(tag & (change >> i)) for i in range(8))
    return F(w*u, 8*256*8)


def verify():
    f, _ = circuit(400, source=source)
    n, original = f.full()
    perm, clauses = rename(n, original, Random(7161))
    print("numbered", n, len(clauses), flush=True)
    assert all(c.bit_count() == 4 and mean(c,0) == F(1-2*(j >> 2), 8)
               and mean(c,1) == 0 for j,c in enumerate(CHANGES))
    def position(name):
        support = {abs(perm[x]) for x in (name, *PADS)}
        k, = (i for i,c in enumerate(clauses) if set(map(abs,c)) == support)
        return k, clauses[k].index(-perm[name])
    spots = {name:position(name) for name in (T, SWITCH)}
    print("old switch", SWITCH, "signed position", spots[SWITCH], flush=True)
    def pin(name, value):
        i, j = spots[name]
        c = list(clauses[i])
        c[j] = (2*value-1)*perm[name]
        clauses[i] = tuple(c)
    outputs = {}
    for t, g in product(range(2), repeat=2):
        rows, true, z, _ = source(t,g)
        diff = [(v,w) for a,b in zip(original[:len(rows)],rows,strict=True)
                for v,w in zip(a,b,strict=True) if v != w]
        assert diff == [(-name,name) for name,v in ((T,t),(SWITCH,g)) if v]
        pin(T,t)
        pin(SWITCH,g)
        a,b = (relabel(w,perm) for w in f.pair(true))
        assert a != b and satisfied(clauses, a, b)
        assert all(((w >> (abs(perm[T])-1)) & 1) ^ int(perm[T] < 0) == t
                   for w in (a,b))
        physical = sum(((a^b) >> (abs(perm[f.tags[i,i]])-1) & 1) << i for i in range(8))
        assert physical == CHANGES[z&7]
        outputs[t,g] = z
        print('T, switch, address, change', t, g, z, physical, flush=True)
    assert outputs[0,0] ^ outputs[0,1] == 8
    assert outputs[1,0] ^ outputs[1,1] == 8 ^ 12
    def product_score(t, shift, tap):
        z = outputs[t,0]
        return mean(CHANGES[z&7], 0)*mean(CHANGES[(z ^ 8 ^ (12*shift))&7], tap)
    true = sum(product_score(t,t,t) for t in range(2))/2
    shared = sum(product_score(t,u,u) for t,u in product(range(2),repeat=2))/4
    wrong = sum(product_score(t,u,t) for t,u in product(range(2),repeat=2))/4
    assert true == shared == F(1,128) and wrong == 0
    print('true, shared, stale', true, shared, wrong)


if __name__ == '__main__':
    verify()
