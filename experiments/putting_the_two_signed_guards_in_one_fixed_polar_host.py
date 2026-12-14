"""Apply the displayed fixed-polar compiler to both actual signed children.

Evaluate every row at two holes. The larger examples are counted only.
The common test word comes from the successful sibling. The receiver's
independent matching test certifies emptiness of the other child.
"""
from itertools import combinations
from math import comb

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import fixture
from matching_the_affine_syndromes_of_hidden_choice_blocks import read


def slots(printed):
    out = set()
    for row in printed:
        key = tuple(sorted(row,key=abs))
        out.add((tuple(map(abs,key)),sum(int(v<0)<<j for j,v in enumerate(key))))
    assert len(out) == len(printed)
    return out


def outer(n, printed, word, slack, expected):
    a,b,r = 1,1,0
    active = slots(printed)
    # Definitions are the intended values, then independently checked below.
    Y = {(u,v):word[u]*word[v] for u,v in combinations(range(1,n+1),2)}
    assert a*b == 1 and not a*r
    assert all(not r*x for x in word.values())
    assert all(Y[i,j] == (word[i]&word[j]) and not r*Y[i,j] for i,j in Y)
    base = 2+n+2*len(Y)
    false = set()
    for i,j,l in combinations(range(1,n+1),3):
        triple = i,j,l
        t = Y[i,j]*word[l]
        assert t == (word[i]&word[j]&word[l]) and not r*t
        values = (a,word[i],word[j],Y[i,j],word[l],Y[i,l],Y[j,l],t)
        # Each active slot uses the linear sum over supersets of the
        # requested negative-literal mask. The other slots still have rw.
        for mask in range(8):
            q = r*slack
            if (triple,mask) in active:
                q ^= sum(x for u,x in enumerate(values) if u&mask == mask)%2
            if q:
                false.add((triple,mask))
        base += 10
    assert base == 2+n+2*comb(n,2)+10*comb(n,3)
    failed = [row for row in printed if not any(word[abs(x)] == (x>0) for x in row)]
    assert false == slots(failed) and len(false) == expected
    return base


def run(sign):
    left,right = [fixture(2,pin,sign)[3] for pin in (0,1)]
    n = max(abs(x) for row in left for x in row)
    assert n == max(abs(x) for row in right for x in row)
    s,w,_ = read(left)
    assert s == "verified" and read(right)[0] == "empty"
    assert set(w) == set(range(1,n+1))
    # With identical permutations of gate names, changing just the
    # right-hand sides preserves the triple supports. Inspect the exact masks.
    assert {t for t,m in slots(left)} == {t for t,m in slots(right)}
    delta = len(slots(left) ^ slots(right))
    assert delta and delta%8 == 0
    rejected = sum(not any(w[abs(x)] == (x>0) for x in row) for row in right)
    assert rejected == delta//8
    for pin,printed in enumerate((left,right)):
        for slack in (0,1):
            cnt = outer(n,printed,w,slack,rejected*pin)
            print("sign pin slack, variables checks, changed slots, failures",
                  sign,pin,slack,3+n+comb(n,2)+9*comb(n,3),cnt,delta,rejected*pin)
    return delta


if __name__ == "__main__":
    assert run(0) == run(1)
    n = 7016  # Counted in checking_every_gate_on_the_exclusive_choice_pin.
    print("five holes (counts only)",3+n+comb(n,2)+9*comb(n,3),
          2+n+2*comb(n,2)+10*comb(n,3))
