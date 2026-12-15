"""The same-seed analysis for the original public mask experiment.

On a small affine family, quotient all masks by their evaluation vector,
pay every coin branch, check the physical lifts, then compare the exact
conditional masses with an independent rank transition calculation.
"""
from fractions import Fraction as F
from itertools import product
from operator import xor
from functools import reduce

from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify


def forced(survivors):
    return F(1, 1 << (survivors-1)) if survivors else F(0)


def law(free, q):
    """Tuple entries count the dimension of the residual affine space.

    Include every width for small q. For astronomical domains report the
    lower and upper endpoint via the geometric first moment tail.
    """
    L = 1 << free
    amount = [F(0)]*free+[F(1)]
    limit = min(q, 3*L+40)
    mass, support = F(0), F(0)
    for m in range(limit):
        weight = F(q-4, q*q)+(F(4, q) if m == 0 else F(0))
        mass += weight*sum(v*forced(1 << k) for k, v in enumerate(amount))
        if m <= free:
            support += weight*amount[free-m]
        nxt = [F(0)]*len(amount)
        for k, v in enumerate(amount):
            nxt[k] += v*F(1, 2 << k)
            if k:
                nxt[k-1] += v*(1-F(1, 1 << k))
        amount = nxt
    tail = F(2*L, q << limit) if limit < q else F(0)
    return mass, mass+tail, support


def brute(free, q):
    """Every row acts by one of 2^(free+1) affine functions, independently."""
    L = 1 << free
    amounts = {tuple(range(L)): F(1)}
    mass = support = F(0)
    for m in range(q):
        weight = F(sum(int((0 if v < 4 else u) == m)
                       for u in range(q) for v in range(q)), q*q)
        nxt = {}
        for vals, prob in amounts.items():
            mass += weight*prob*forced(len(vals))
            if len(vals) << m == L:
                support += weight*prob
            for a in range(2*L):
                live = tuple(x for x in vals if not parity(a & (2*x+1)))
                nxt[live] = nxt.get(live, F(0)) + prob/(2*L)
        amounts = nxt
    return mass, mass, support


def masks(tags, D):
    """One representative for each evaluation, with uniform fiber sizes."""
    lead = {0: 0}
    for i in range(D):
        t = sum(((tag >> i) & 1) << j for j, tag in enumerate(tags))
        if t not in lead:
            lead.update({a ^ t: b ^ (1 << i) for a, b in lead.items()})
    assert len(lead) == 1 << len(tags)
    return lead


def phase_return(pattern, polarity, X, L, bad=False):
    """Prepare every fair work bit, execute the reply, apply corrected phase
    and undo it, then take the clean component after the inverse Hadamards.
    """
    clean = 0
    is_forced = pattern in {0, (1 << X)-1}
    for coins, fallback in product(range(1 << (L-X)), [0, 1]):
        predict = polarity ^ (pattern & 1) ^ int(bad)
        answer = predict if is_forced and not coins else fallback
        clean += (-1)**(answer ^ polarity)
        if is_forced and not coins:
            assert answer ^ predict == 0
        else:
            assert answer ^ fallback == 0
    return F(clean, 2 << (L-X))


def literal():
    n, free = 6, 2
    L = 1 << free
    clauses = [(-i, x, y) for i in range(3, n+1)
               for x, y in product((-1, 1), (-2, 2))]
    B = HashBody(n, clauses)
    assert [x for x in range(1 << n) if B.verified(x)] == list(range(L))
    p, hi, u = law(free, B.q)
    assert (p, hi, u) == brute(free, B.q)
    alpha = forced(L)
    delta, cond = alpha*u/p, alpha**2*u/p
    print("names", B.n, "bits", B.D, "forced", p, "support", u,
          "bias", delta, "conditional clean", cond)
    tests = 0
    for m in range(free+1):
        rows = [2 << j for j in range(m)] + [0]*(B.q-1-m)
        live = [x for x in range(L) if all(not parity(a & (2*x+1)) for a in rows[:m])]
        X = len(live)
        tags = [B.field.tag(x, B.t) for x in live]
        choices = masks(tags, B.D)
        block = {}
        for a, h in choices.items():
            for z in (0, 1):
                seed = B.history(m, 4, rows, h, z)
                for ans, trial in enumerate(public_rows(B, None, seed)):
                    for j, x in enumerate(live):
                        lift = B.complete(seed, ans, [x])
                        expected = int(ans == (z ^ ((a >> j) & 1)))
                        assert verify(B, seed, ans, trial, lift) == expected
                        tests += 1
                term = phase_return(a, z, X, L)
                assert phase_return(a, z, X, L, True) == -term
                if a in block:
                    assert block[a] == term
                block[a] = term
        coeff = [sum((-1)**parity(a & c)*v for a, v in block.items())/len(block)
                 for c in range(len(block))]
        assert coeff == [alpha*parity(c) for c in range(1 << X)]
        for c, amplitude in enumerate(coeff):
            if amplitude:
                js = [j for j in range(X) if c >> j & 1]
                tag = reduce(xor, [tags[j] for j in js])
                assert sorted(B.field.unpack(tag, B.t)) == sorted(live[j] for j in js)
        seen = sum(r*r for r in coeff)
        assert seen*forced(X) == alpha**2
        print(" width", m, "bucket", live, "labels", sum(r != 0 for r in coeff),
              "clean", seen)
    print("signed activations", tests)


if __name__ == "__main__":
    literal()
    for s in (2, 3, 4, 5, 6, 7, 8, 9):
        L = 1 << s
        q = 2 << L  # n=2^L, q=2^(L+1)
        lo, hi, u = law(s, q)
        assert (hi-lo) < lo/F(10**12)
        assert F(s+1, 8) <= q*u <= s+5
        # The clean return given forcing is exactly delta^2 P/U.
        assert 3/F(32) <= lo*q <= hi*q <= 18
        assert hi/u-lo/u < F(1, 10**12)
        print(" log2 n", L, "qP %.7f qU %.7f clean/delta^2 %.7f" %
              (q*lo, q*u, lo/u))
