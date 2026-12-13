"""Tie-sensitive graph phase decoding directly on a marked check column."""

from itertools import combinations, product
from collections import Counter

from tagged_rings_for_exact_affine_prism_switches import sites, small_masks
from three_sparse_checks_for_affine_prism_disclosure import shell_vote


def syndrome(columns, mask):
    ans = 0
    for j in sites(mask):
        for r in columns[j]:
            ans ^= 1 << r
    return ans


def exhaustive():
    choices = [s for k in range(3) for s in combinations(range(3),k)]
    c = Counter()
    for cols in product(choices, repeat=4):
        table = [syndrome(cols,x) for x in range(16)]
        for pos,t in product(range(4), (1,2)):
            valid = not any((x >> pos) & 1 and x.bit_count() <= 2*t and not h
                            for x,h in enumerate(table))
            try:
                shell_vote(3,cols,pos,t,0)
            except ValueError:
                assert not valid
                c["unprotected"] += 1
                continue
            assert valid
            c["protected"] += 1
            for x in small_masks(4,t):
                bit, score = shell_vote(3,cols,pos,t,table[x])
                assert bit == (x >> pos) & 1
                assert (score >= t+1 if bit else score <= t)
                c["tie"] += score == t
                c["queries"] += 1
    assert c["protected"]+c["unprotected"] == 2*4*7**4
    assert c["tie"]
    print("All ordered four-column matrices on three checks", dict(c))


def cycle(t, length):
    # Delete the last vertex equation. The marked 0--last edge now has column weight one.
    cols = [(0,)] + [(i,i+1) for i in range(length-2)] + [(length-2,)]
    cases = 0
    if length == 2*t:
        lhs = (1 << t)-1
        rhs = ((1 << length)-1)^lhs
        assert syndrome(cols,lhs) == syndrome(cols,rhs)
        try:
            shell_vote(length-1,cols,0,t,syndrome(cols,lhs))
        except ValueError:
            return
        raise AssertionError("a short cycle was accepted")
    highs, lows = [], []
    for word in small_masks(len(cols),t):
        ans, score = shell_vote(length-1,cols,0,t,syndrome(cols,word))
        assert ans == word & 1
        (highs if ans else lows).append(score)
        cases += 1
    assert max(lows) == t and min(highs) == t+1
    return cases, lows.count(t), highs.count(t+1)


if __name__ == "__main__":
    exhaustive()
    totals = [0,0,0]
    for t in range(1,10):
        cycle(t, 2*t)
        result = cycle(t,2*t+1)
        totals = [a+b for a,b in zip(totals,result)]
    print("Odd cycles, reached histories, ties at zero, least positive votes", 9, *totals)
