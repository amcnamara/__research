"""Four designed offsets. --literal checks three groups of four signed pairs."""
from argparse import ArgumentParser
from collections import Counter
from functools import partial
from itertools import combinations, product
from random import Random

from inactive_literal_stars_on_repeated_address_shifts import pin
from reusing_the_same_offsets_in_two_address_reports import (
    START, PAD, CHANGES, circuit, failed, make_source, parity, rename,
    relabel, satisfied, score, sign, ternary,
)


# A and B are measured, as are their zero pin Z and the preceding edge's Q.
# For this short example only, C is held at zero, its literal is negative.
A, B, Z, Q = range(START,START+4)
C, D = PAD-3,PAD-4
GROUPS = ((Z,Q,D,*range(260,320)), (C,*range(320,382)))
SITES = (A,B,*GROUPS[0],*GROUPS[1])
OFFSETS = (0,3,4,7)


def cell():
    clauses = [(C,A,Q),(-A,B,Z),(-B,-C,D)]
    for group in GROUPS:
        assert len(group)==63
        clauses.extend(tuple(group[abs(a)-1]*(1 if a>0 else -1) for a in c)
                       for c in pin())
    pairs = Counter(tuple(sorted((abs(x),abs(y)))) for c in clauses
                    for x,y in combinations(c,2))
    assert len(set(SITES))==128 and set(pairs.values())=={1}
    return clauses


ROWS = cell()


def word(y):
    return {name: (y>>i)&1 if i<4 else 0
            for i,name in enumerate((A,B,Z,Q,*(n for n in SITES if n not in (A,B,Z,Q))))}


def source(u,v):
    rows,old,z,m = make_source(3,first_row_delta=(u^v)<<1,second_row_delta=v<<1)
    assert m<260
    for name in SITES:
        for c in ternary((name if name in (A,B) else -name,), PAD):
            rows.remove(c)
    rows.extend(ROWS)
    assert satisfied(rows,old,old)
    return rows,old,z,m


def small():
    base = make_source(3)[2]
    calls = [failed(word(y),ROWS) for y in range(16)]
    assert [v for v in range(16) if not calls[v]]==[3]
    groups = Counter()
    for u in range(16):
        reports = tuple(calls[u^v] for v in OFFSETS)
        inferred = sum(1 in r for r in reports)
        assert inferred==parity(u&3)
        groups[reports] += 1
        for v in OFFSETS:
            assert source(u,v)[2]==base^inferred
    print('count',len(ROWS),base,'multiplicities',Counter(groups.values()),flush=True)
    assert all(calls[8^v]==calls[11^v] for v in OFFSETS)
    assert sum(1 in calls[9^v] for v in OFFSETS)==1


def literal(u,v,*,observe=None):
    old = partial(source,u,v)
    _,_,z,_ = old()
    f,truth = circuit(400,source=old)
    n,plain = f.full()
    rename_map, numbered = rename(n,plain,Random(847))
    del plain
    wa,wb = (relabel(w,rename_map) for w in f.pair(truth))
    assert wa!=wb and satisfied(numbered,wa,wb)

    def signed(c):
        return tuple(sorted(rename_map[abs(l)]*(1 if l>0 else -1) for l in c))
    want = set(map(signed,ROWS))
    sites = {abs(rename_map[i]) for i in SITES}
    sub = {}
    for i,c in enumerate(numbered):
        if abs(c[0]) in sites:
            k = tuple(sorted(c))
            if k in want:
                sub.setdefault(k,i)
    assert set(sub)==want
    indices = [sub[signed(row)] for row in ROWS]
    observed = [numbered[i] for i in indices]
    table = []
    for y in range(16):
        named = {abs(rename_map[i]):bit^(rename_map[i]<0) for i,bit in word(y).items()}
        table.append(failed(named,observed))
        assert table[-1]==failed(word(y),ROWS)

    raw = sum(((wa^wb)>>(abs(rename_map[f.tags[i,i]])-1)&1)<<i for i in range(8))
    assert raw == CHANGES[z&7]
    base = make_source(3)[2]
    gain = score(raw,base&1)
    assert gain*8==sign(u&3)
    r = table[u^v]
    if observe is not None:
        observe(f.tags,rename_map,wa,wb,r)
    print('u,v,z,change,gain,n,clauses,failures,ab',u,v,z,raw,gain,n,len(numbered),
          len(r),int(1 in r),flush=True)
    return r, gain


def complete():
    by_query = {}
    for u in (8,11,9):
        reports, gains = zip(*(literal(u,v) for v in OFFSETS))
        assert len(set(gains))==1
        estimate = sum(1 in r for r in reports)
        assert estimate==parity(u&3) and gains[0]*8==sign(estimate)
        by_query[u] = reports, gains[0]
    assert by_query[8]==by_query[11]
    assert by_query[9][0]!=by_query[8][0] and by_query[9][1]==-by_query[8][1]


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--literal',action='store_true')
    small()
    if parser.parse_args().literal:
        complete()
