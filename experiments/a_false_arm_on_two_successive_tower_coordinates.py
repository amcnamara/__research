"""Check affine lines in the actual activation tower on a reduced false arm.

The false branch here forces a single contradictory pair. No small-instance
proof lower bound is inferred. Both demanded signs are checked on the same
random affine prefix, including every physical gate and every source row.
"""
from collections import Counter
from random import Random

from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    public_rows, slot, verify)
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody, parity
from testing_the_rank_profile_of_a_signed_power_mask import rank, tag


def source():
    # g,u are the first two names. g=0 forces the whole source to zero.
    # g=1 forces u and its negation. Pad using the actual proper rows.
    return sorted({tuple(sorted(c, key=abs))
                   for head in [(-1,2), (-1,-2)] + [(-i,1) for i in range(2,17)]
                   for c in ternary(head, 16)})


def evaluate(trial, body, hist, bit, vals):
    """Check all active signed clause offsets directly via the two primes."""
    fail = []
    val = body.complete(hist, bit, [vals])
    assert val[:body.mark] == (*hist,bit)
    rows = {body.n+slot(body.n,c): c for c in body.base}
    for place, a, b in trial:
        if place < body.mark:
            assert a == b == 1+val[place]
            continue
        c = rows[place]
        z = sum((1 if i > 0 else -1)*(val[abs(i)-1]-2) for i in c)
        dead = (a+z) % 3 == (b+z) % 5 == 0
        assert dead == all((val[abs(i)-1] == 0) == (i > 0) for i in c)
        if dead:
            fail.append(c)
    return fail


def lines(body):
    f = body.field
    tau = 1 << 8
    choices = []
    for a in range(1, 1 << 16, 4):
        if f.mul(tau, a) & 3:
            continue
        points = tuple(f.mul(a, tau ^ y) for y in range(4))
        assert tuple(x & 3 for x in points) == (0,1,2,3)
        ys = tuple(tag(16, x, body.t) for x in points)
        assert rank(points) == 3 and rank(v >> 1 for v in ys) == 4
        choices.append((a, points, ys))
    assert len(choices) == 4096
    return choices


def pair_support(choices):
    """Count rank defects, including identical choices, with one line fixed."""
    f = Alphabet(16)
    tau = 1 << 8
    S = [i ^ f.mul(j, tau) for i in range(4) for j in range(4)]
    a, p, v = choices[0]
    bad = Counter()
    for b, q, u in choices:
        near = len({f.mul(c,x) for c in (a,b) for x in S}) < 31
        dep = rank((*p,*q)) < 6
        bad["line comparison"] += near
        bad["row comparison"] += dep
        assert not dep or near
        bad["mask comparison"] += rank(t >> 1 for t in (*v,*u)) < 8
    return bad


def test():
    rng = Random(448)
    body = HashBody(16, source())
    choices = lines(body)
    print(body.n, len(body.base), len(choices), pair_support(choices))
    assert all(body.verified(x) == (x == 0) for x in range(1 << 16))
    for a, p, v in choices[:5]:
        assert v == tuple(body.field.tag(x, body.t) for x in p)
    tally = Counter()
    for i in range(48):
        base = rng.getrandbits(16) << 1
        mask = rng.getrandbits(body.D)
        z = rng.getrandbits(1)
        # The two prefix constants give a live or a dead genuine arm.
        # Check equal signs on every point of the line, including y=0.
        hits = {key: [] for key in range(4)}
        for a, xs, tags in choices:
            r = [parity(base & (x << 1)) for x in xs]
            if len(set(r)) != 1:
                continue
            f = [z ^ parity(mask & t) for t in tags]
            if len(set(f)) == 1:
                hits[2*r[0]+f[0]].append((a,xs))
        tally[min(map(len,hits.values()))] += 1
        if not min(map(len,hits.values())):
            c = Counter()
            for _, points, _ in choices:
                values = {parity(x & (base >> 1)) for x in points}
                c[tuple(sorted(values))] += 1
            print("missing case", i, base >> 1, c, {k: len(t) for k,t in hits.items()})
        if i:
            continue
        assert min(map(len,hits.values())) > 0
        A = [base]+[rng.getrandbits(17) for _ in range(body.q-2)]
        for order in range(2):
            hist = body.history(1, 4, A, mask, z ^ order)
            trials = public_rows(body, None, hist)
            right = order ^ z ^ parity(body.field.tag(0, body.t) & mask)
            assert verify(body, hist, right, trials[right], body.complete(hist, right, [0]))
            assert not verify(body, hist, 1-right, trials[1-right],
                              body.complete(hist, 1-right, [0]))
            for b in range(2):
                a, xs = hits[b ^ order][0]
                for y in (1,3):
                    fail = evaluate(trials[b], body, hist, b, xs[y])
                    assert len(fail) == 1
                    assert all(i in body.old for i in map(abs, fail[0]))
                    u = 1 if y == 1 else -1
                    assert -body.old[0] in fail[0] and u*body.old[1] in fail[0]
                print("actual signed trial", b, "right", right, "line", a, xs)
    # Orientation fixed by a constant mask, or by a fixed core name,
    # breaks at least one of the two embeddings.
    for mask in (1, 2):
        counts = [sum(all(parity(t & mask) == b for t in ys)
                      for a, p, ys in choices) for b in (0,1)]
        assert counts == ([0,len(choices)] if mask == 1 else [0,0])
        print("constant or first name", mask, counts)
    print("minimum over four", sorted(tally.items()), "trials", sum(tally.values()))


if __name__ == "__main__":
    test()
