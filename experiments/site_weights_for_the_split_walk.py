"""Check a native drift certificate with one fixed weight for the pinned-site rows."""

from fractions import Fraction as F
from itertools import product
from random import Random

from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from repairing_printed_failed_clauses import failed
from walking_after_mandatory_occurrence_splitting import SplitRows


def core_p(s):
    return F(3, 2)*s*(232-s)


def guards(s):
    return F(21, 4)*s*(32-s)


def dummy(s):
    return F(3, 2)*s*(6-s)


def core_q(s, eps):
    return 693*s + eps*F(3, 2)*s*(13-s)


def literal_bounds(eps):
    qp = lambda s: core_q(s, eps)
    tested = 0
    for h, length, expected in ((core_p, 7, -1), (guards, 16, -F(7, 2)),
                                (dummy, 6, -1), (qp, 6, -eps)):
        for s in range(1, length):
            assert (h(s-1)+h(s+1)-2*h(s))/3 == expected
            tested += 1
    for a, b in product(range(1, 8), range(16)):
        assert (core_p(a-1)-core_p(a)+2*(guards(b+1)-guards(b)))/3 <= -1
        tested += 1
    for pattern in ((0, 1), (1, 0), (1, 1)):
        for s, z, dsign in product(range(sum(pattern), 15+sum(pattern)),
                                   range(7), (-1, 1)):
            if not 0 <= z+dsign <= 6:
                continue
            gain = sum(guards(s+1-2*bit)-guards(s) for bit in pattern)
            assert (gain+dummy(z+dsign)-dummy(z))/3 <= -1
            tested += 1
    for s, a, b in product(range(1, 7), range(7), range(7)):
        gain = qp(s-1)-qp(s)+core_p(a+1)-core_p(a)+core_p(b+1)-core_p(b)
        assert gain/3 <= -eps
        tested += 1
    cap = F(705, 2)+12*eps
    for s, a, b in product(range(1, 8), range(6), range(6)):
        gain = core_p(s-1)-core_p(s)+qp(a+1)-qp(a)+qp(b+1)-qp(b)
        assert gain/3 <= cap
        tested += 1
    return tested


def full_checks(k, rng):
    model = SplitRows(frontend(k, oriented_graph(k, rng)))
    owner = {v: i for i, vs in model.fibers.items() for v in vs}
    zero_drift = [0]*model.clones
    for i, vs in model.fibers.items():
        if i <= 2*k or (i > 4*k and (i-4*k-1) % 3 == 1):
            for v in vs:
                zero_drift[v-1] = 1
    half = [rng.randrange(2) for _ in range(model.clones)]
    one = [0]*model.clones
    one[model.fibers[2*k+1][1]-1] = 1
    count = slots = 0
    for word in (zero_drift, half, one):
        sums = {i: sum(word[v-1] for v in vs) for i, vs in model.fibers.items()}
        for rate in (1409, 1410, 1411, 1506):
            eps = min(F(1), max(F(0), F(rate-1410, 96)))
            gen = sq = total = 0
            pf = out = 0
            for j, row in enumerate(model.effective):
                if not failed(row, word):
                    continue
                first = owner[abs(row[0])]
                local_p = j < 8*k if j < model.work_count else not 2*k < first <= 4*k
                pf += local_p
                out += 8*k <= j < 12*k
                w = rate if local_p else 1
                total += w
                for v in row:
                    pos = abs(v)-1
                    old = owner[pos+1]
                    s = sums[old]
                    if old <= 2*k:
                        h = core_p
                    elif old <= 4*k:
                        h = lambda t: core_q(t, eps)
                    elif (old-4*k-1) % 3 == 2:
                        h = dummy
                    else:
                        first_guard = old-(old-4*k-1) % 3
                        s = sums[first_guard]+sums[first_guard+1]
                        h = guards
                    delta = h(s+1-2*word[pos])-h(s)
                    gen += w*delta/3
                    sq += w*delta*delta/3
                slots += 3
            assert out <= 4*pf
            if word is zero_drift and rate <= 1410:
                assert gen == k*(1410-rate) and pf == k and out == 4*k
            if rate >= 1410:
                assert gen <= 0 and sq >= F(3, 2)*total
            if rate > 1410:
                slope = min(eps, (rate-1410-48*eps)/(rate+4))
                assert gen <= -slope*total
            count += 1
    return count, slots


if __name__ == "__main__":
    print("Local counts and literal changes:", sum(literal_bounds(x) for x in (F(0), F(1, 96), F(1))))
    rng = Random(13179)
    cases = [full_checks(k, rng) for k in (4, 9)]
    print("Full weighted generators and marked choices:", *map(sum, zip(*cases)))
