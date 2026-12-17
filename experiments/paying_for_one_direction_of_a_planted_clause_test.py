"""One direction of the signed plant, on a true and substituted measurement.

All hidden words are confined to assertions and the print generator.
The fresh signer uses a dependence of the public aggregate rows. Its
finite success probability drops exponentially at the original scale.
"""

from fractions import Fraction
from random import Random
from sys import argv
from unittest.mock import patch

from peeling_the_clause_subsets_from_address_measurements import (
    bit, signs, table, block_formula, project, signed_pair, tap)

N = 8
T = 4
X = 0x95
F = block_formula(N, X)
SOURCE = (1 << (N+1)) - 1


def apply(forms, u):
    image = 0
    while u:
        mask = u & -u
        image ^= forms[mask.bit_length()-1]
        u ^= mask
    return image


def extend(P):
    # Old bit i has affine coefficient 2^(i+1).
    forms = [1] + [2 << j for j in range(N)]
    clauses = list(F)

    def new(a):
        forms.append(a)
        return 1 << (len(forms)-2)

    def enforce(d, predicate):
        assert d.bit_count() == 3
        names = [1 << i for i in range(d.bit_length()) if d >> i & 1]
        for w in table(names):
            if not predicate(w):
                clauses.append((d,w))

    pad = [new(0) for _ in range(12)]
    for j in range(0,12,3):
        enforce(sum(pad[j:j+3]),lambda w: w == 0)
    state = new(P & 1)
    enforce(state | pad[0] | pad[1],lambda w: bool(w & state) == bool(P & 1))
    for j in range(N):
        x = 1 << j
        source = state
        if P & (2 << j):
            state = new(forms[-1] ^ (x << 1))
            enforce(source | x | state, lambda w: not bit(w))
        else:
            state = new(forms[-1])
            enforce(source | state | pad[0],lambda w: bit((source|state)&w)==0)
    assert forms[-1] == P
    tail = []
    flip = state
    for j in range(N):
        x = 1 << j
        source = state
        state = new(forms[-1] ^ (x << 1))
        flip |= state
        for bad in table([source,x,state]):
            if not bit(bad):
                continue
            d = source | x | state
            clauses.append((d,bad))
            while d:
                tail.append((d, -signs(bad & d)))
                d = (d-1) & (source | x | state)
    return forms, clauses, tail, flip, pad


def folded(rows):
    return [table(a)[-1] for a in rows]


def aligned(forms, base, rng):
    # Solve the first source block of one share of each row.
    shares = []
    for b in base:
        rows = [rng.getrandbits(len(forms)) for _ in range(5)]
        rows[0] &= ~SOURCE
        rows[0] |= b ^ apply(forms, table(rows)[-1])
        shares.append(rows)
    assert [apply(forms, row) for row in folded(shares)] == base
    return shares


def dual_score(forms, aggregate):
    # Public lookup of an inferred parity. No satisfying word supplied.
    signals = table([apply(forms, row) for row in aggregate])
    assert len({a >> 1 for a in signals}) == len(signals)

    def predict(target, z):
        for i, v in enumerate(signals):
            if target >> 1 == v >> 1:
                return signs((i & z) ^ (target ^ v))
        return 0
    return predict


def kernel(aggregate, flip, pad):
    for f in table(pad):
        if not project(aggregate, (flip ^ f) << 1):
            return flip ^ f
    raise AssertionError("insufficient spare rank")


def check():
    rng = Random(55)
    auxiliary = [[rng.getrandbits(N+1) for _ in range(5)] for _ in range(T)]
    base = folded(auxiliary)
    assert len({v>>1 for v in table(base)}) == 1 << T
    # One affine row reserved as the actual challenge in the outer source.
    fixed = None
    natural, control, fake, held = 0, 0, 0, 0
    price = count = moved = 0
    points = []
    offset = extend(0)[0]
    for P in range(1 << (N+1)):
        forms, clauses, tail, S, pad = extend(P)
        shares = aligned(forms,base,rng)
        aggregate = folded(shares)
        D = kernel(aggregate,S,pad)
        # Check actual extension and readings on the generator's side.
        word = project(forms,(X<<1)|1)
        assert word & 1 and word>>1 & ((1<<N)-1) == X
        assert all(word>>1 & s != f for s,f in clauses)
        z0 = project(aggregate,word)
        assert z0 == project(base,(X<<1)|1)
        price_d = dual_score(forms,aggregate)
        bias = hits = active = true_active = 0
        for i,(d,a) in enumerate(tail):
            u = (i % ((1<<T)-1)) + 1
            h = (d << 1) ^ table(aggregate)[u]
            y = a * signs(u & z0)
            residual = y * signs(h & word)
            assert residual == a * signs((d << 1) & word)
            bias += residual
            assert bit(h & (D << 1)) == bit(d & S)
            if not bit(d & S):
                continue
            active += 1
            true_active += residual
            # Terms for one fixed choice of d have target W=P+offset.
            W = apply(forms, d << 1)
            assert W ^ P == apply(offset,d << 1)
            t = bit(W & ((X<<1)|1))
            assert signs(t) == signs((d << 1) & word)
            natural += signs(t) * a
            paid = signs(t) * price_d(W,z0)
            control += paid
            wrong = sum(signs(z & 1)*price_d(W,z >> 1)
                        for z in range(1 << (T+1)))
            assert wrong == 0
            fake += wrong
            held += sum(signs(t)*price_d(W,z) for z in range(1 << T))
            hits += paid
            if paid and W >> 1:
                points.append((W,P,d,z0,price_d(W,z0)))
                if fixed is None:
                    # Keep one charged finite dependent reading for the print.
                    w = [rng.getrandbits(N+1) for _ in range(5)]
                    w[0] ^= W ^ table(w)[-1]
                    fixed = [w] + auxiliary
            count += 1
        assert active == 16*N and len(tail)==28*N
        assert bias == 4*N and true_active == 0
        price += active - 7*hits
        moved += 1
    assert len(points) > 0
    assert control == count * (1 << T) // (1 << N)
    assert held == count * (1 << T) // (1 << N)
    print("all P, paid terms, nonconstant verified hits",moved,count,len(points))
    print("natural, comparison, fake, independent extra",
          Fraction(natural,count),Fraction(control,count), Fraction(fake,count << (T+1)),
          Fraction(held,count << T))
    print("directional deficiency, natural and comparison",
          Fraction(4,49), Fraction(price,7*28*N*moved))
    assert fixed is not None
    Q = folded(fixed)
    true = project(Q,(X << 1)|1)
    W,P,d,z0,v = points[0]
    assert Q[0]==W and true == 2*z0 + int(v<0)
    print("one charged example", W,P,d,true)
    return fixed,true


def admissible():
    # Choose a high map by a public test on all roots. If three highs
    # coincide the one remaining low bit cannot make all hits distinct.
    rng = Random(633)
    for trial in range(300):
        H = [[rng.randrange(128) for _ in range(2)] for _ in range(4)]
        blocks = [tap.high(H,u) for u in tap.X]
        if any(max(t.count(v) for v in t) > 2 for t in blocks):
            continue
        images = {tap.chord(u) for u in blocks}
        ranks = {}
        for r in sum(H,[]):
            tap.insert(ranks,r>>1)
        if len(ranks)==6 and 0 not in images and len(images)>=5:
            assert tap.perfect(range(1,5),images) is None
            print("public high map trial",trial+1,H)
            return H
    raise AssertionError


if __name__ == "__main__":
    fixed,z = check()
    if "--print" in argv:
        with patch.object(tap, "generator", admissible):
            signed_pair(F,N,X,fixed,z)
