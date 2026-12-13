"""Test the top-row multiplier rule on a Boolean public equation space."""

from collections import Counter
from itertools import combinations

from closed_public_products_below_the_last_degree import bits, evaluate, search
from surviving_public_selector_monomials import product_term
from testing_public_signed_triples_without_a_complete_border import acquire, encode, polar, solve


def times(f, linear):
    result = set()
    for i in bits(linear):
        result ^= product_term(f, i)
    return result


def add(pivots, f):
    f = set(f)
    while f:
        v = max(f, key=lambda u:(u.bit_count(), u))
        if v not in pivots:
            pivots[v] = f
            return True
        f ^= pivots[v]
    return False


def admitted(rows, a, d):
    """Basis images for all combinations surviving the degree cut."""
    pivots = {}
    for row in rows:
        p = times(row, a)
        high = {v for v in p if v.bit_count()>d}
        while high and max(high) in pivots:
            h,q = pivots[max(high)]
            high ^= h
            p ^= q
        if high:
            pivots[max(high)] = high,p
        else:
            yield p


def close(n, d, eqs, *, all_directions=False):
    rows = {}
    for f in eqs:
        if any(v.bit_count()>d or not 0<=v<1<<n for v in f):
            raise ValueError("out of degree or outside variables")
        add(rows,f)
    if all_directions:
        # Exponential small-instance comparator, never needed by the reader.
        directions = range(1,1<<n)
    else:
        units = [1<<i for i in range(n)]
        directions = units + [a^b for a,b in combinations(units,2)]
    while True:
        old = list(rows.values())
        census = Counter()
        for a in directions:
            out = list(admitted(old,a,d))
            census[len(out)] += 1
            for p in out:
                add(rows,p)
        if len(old)==len(rows):
            return old,dict(census)


def census(n, d, eqs, expected):
    strong, counts = close(n,d,eqs,all_directions=True)
    assert len(strong)==len(eqs)
    weak, _ = close(n,d,eqs)
    assert search(n,d,weak) == search(n,d,strong) == search(n,d,eqs)
    good, report = search(n,d,strong)
    actual = [z for z in range(1<<n) if all(not evaluate(f,z) for f in eqs)]
    assert not good and len(actual)==expected
    assert len(report["closed"])==len(report["leaves"])==1
    assert all(not evaluate(report["closed"][0],z) for z in actual)
    extra = strong + report["closed"]
    assert not search(n,d,extra)[1]["closed"]
    print("degree, direction census, solutions, stable, leaves",d,counts,
          len(actual),report["closed"],report["leaves"])
    return actual,report


def main():
    w = {3,12,48}
    cubic = [times(w,1<<i) for i in range(9)] + [{i<<6 for i in range(8)}]
    census(9,3,cubic,252)
    for sign in range(2):
        eqs = [{1+2**i} for i in range(1,7)]+[{0,6,24,96}]
        rows, _ = encode(7,eqs,sign,2005+sign)
        n,eqs,expand,gates,free = acquire(rows)
        assert n==7 and gates==9 and not free and min(map(polar,eqs))==6
        actual,report = census(n,2,eqs,28)
        assert solve(rows)[0]==[]
        words = set()
        for z in actual+report["leaves"]:
            word = expand(z)
            valid = all(any(word[abs(i)]==int(i>0) for i in c) for c in rows)
            assert valid == (z in actual)
            if valid:
                words.add(tuple(sorted(word.items())))
        assert len(words)==28
        print("sign, clauses, actual witnesses",sign,len(rows),len(words))
    # Low-rank comparison. The product x1*(1+x1*x2) and the original
    # equation give 1+x1. Multiplying by t now proves t=0.
    eqs = [{3},{5},{9},{0,6}]
    assert search(4,2,eqs)[1]["leaves"]==[1]
    more,_ = close(4,2,eqs)
    assert search(4,2,more)[0]==[6,14]
    print("pair-direction correction",len(eqs),len(more),[6,14])


if __name__=="__main__":
    main()
