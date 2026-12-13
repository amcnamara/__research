"""A one-sided switched answer can be replaced in the guard predicates.

Replay the original sixty-corner and mixed-payment RUP checks, then verify
eighteen full comparisons, each omitting one guard family. No schedule of
levels on unlisted inputs is claimed.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from check_a_virtual_answer_before_the_last_hall_puncture import (
    LOSS, SHADES, WORDS, MASK, refute,
)
from check_one_missing_prefix_on_six_aligned_hall_pairs import refutation
from check_one_switch_before_the_six_block_hall_projection import lift
from check_two_triples_linked_across_the_hall_switch import (
    BITS, COST, D, F, H, KEEP, P, Q, SWITCH, TERMS, UNPAID,
    label, le, legal, mask, prices,
)

GUARDS = (506, 502, 381)
FAVORITES = (39, 46, 54)
AXES = range(1, 7)


def classes():
    assert MASK == (D, P, Q)
    assert LOSS == ((1, 506), (1, 502), (2, 381))
    for word, missing in zip(FAVORITES, GUARDS, strict=True):
        assert all(word in WORDS[g] for g in MASK)
        assert [g for g in GUARDS if word not in WORDS[g]] == [missing]
    for v in MASK:
        for w in WORDS[v]:
            exact = sum(1 << i for i in [j for j in range(6) if w >> j & 1][:4])
            assert exact in WORDS[v]
            assert any(exact not in WORDS[g] for g in GUARDS)
    for i in AXES:
        for bit, favorite in zip((P,Q), (54,46), strict=True):
            # Check every local price-four submask, even outside the
            # 180 guard tests in which this construction is used.
            assert all(favorite in WORDS[g] for g in range(F+1)
                       if COST[g] == 4 and g & bit == g)
            w = lift(19, 3*(i-1), 3, favorite)
            for g in GUARDS+TERMS:
                lifted = mask((i,), (g,))+(1,)
                if g & bit == g:
                    assert legal(lifted, w)
    print("All twelve one-sided substitutions and eighteen guard classes")


def charts(skip):
    for t in combinations(AXES, 3):
        tests = [None]+[(i,j) for i,j in SHADES if i+1 not in t and (i,j) != skip]
        for guard in tests:
            fixed = () if guard is None else ((guard[0]+1,GUARDS[guard[1]]),)
            yield tuple(mask(t,row,fixed) for row in product(BITS,repeat=3))


def points(skip):
    base = [m for m in product(TERMS,repeat=5) if any(le(m,x) for x in KEEP)]
    cases = {m+(z,) for m,z in product(base, (P,Q,D,F))}
    cases.update(y for group in charts(skip) for y in group)
    return cases


def entry(t, s, report):
    m, z = t[:5], t[5]
    if z == F:
        return label(m,z,s) if le(m,UNPAID) else (28,H)
    if not le(m,UNPAID):
        return (27 if s or z == Q else 26), report
    if s:
        return 26+(m == UNPAID and z == P), report
    return 25+(m == UNPAID), report


@cache
def parents(q):
    choices = (TERMS + GUARDS,)*5 + (TERMS + GUARDS + (F,), (0,1))
    return tuple(product(*(tuple(g for g in gs if h & g == h)
                           for h, gs in zip(q,choices,strict=True))))


def check(skip):
    report = lift(19, 3*skip[0], 3, FAVORITES[skip[1]])
    table = {q+(s,): entry(q,s,report) for q,s in product(points(skip),(1,0))}
    assert len(table) == 4640
    prices(table)
    counts = Counter()
    for q,(k,w) in table.items():
        assert legal(q,w)
        p = sum(COST[i] for i in q[:6])+q[6]
        assert p+(q[5] == F) <= k <= p+3
        for h in parents(q):
            if h not in table:
                continue
            r,v = table[h]
            assert k+(w != v) <= r, (skip,q,h,k,r,w,v)
            counts["comparable"] += 1
            counts["changes"] += w != v
            counts["voluntary"] += w != v and legal(q,v)
    for group in charts(skip):
        for s in (0,1):
            assert sum(table[q+(s,)][0] >= 26+s for q in group) >= 6
            counts["triple tests"] += 1
    assert counts["triple tests"] == 380
    return counts


def main():
    classes()
    total = sum((check(guard) for guard in SHADES), Counter())
    print("Checked 18 omissions on 4640 entries each", total, flush=True)
    refutation(False)
    refute(False)


if __name__ == "__main__":
    main()
