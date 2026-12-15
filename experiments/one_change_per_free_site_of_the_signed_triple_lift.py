"""Extend a rare-incidence affine basis to whole signed words.

Promise the cyclic three-choice wiring. The exhaustive search supplies
small-instance comparators only and may take exponential time.
"""
from itertools import product
from random import Random

from check_unconditioned_three_occurrence_native_sources import (
    transformed,literal_score)
from forcing_every_surviving_triple_in_the_twisted_colouring import triples
from rainbow_matchings_in_the_compact_sat_source import printed_rows,RainbowSource


def all_covers(M):
    masks = [sum(1 << (M.q*k+a) for k,a in enumerate(e)) for e in M.triples]
    touch = [[j for j,m in enumerate(masks) if m>>i&1] for i in range(3*M.q)]
    def walk(U,J):
        if not U:
            yield tuple(J)
            return
        choices = min(([j for j in T if (masks[j]&U)==masks[j]]
                       for i,T in enumerate(touch) if U>>i&1),key=len)
        for j in choices:
            yield from walk(U^masks[j],J+[j])
    return list(walk((1<<(3*M.q))-1,[]))


def independent(words):
    span = {}
    for row in words:
        v = 1 | sum(row[x]<<x for x in row)
        while v:
            j = v.bit_length()
            if j not in span:
                span[j] = v
                yield row
                break
            v ^= span[j]


def lift(C,M,covering):
    """Requires an affine spanning list of actual covers."""
    base = list(independent(M.old_word(J) for J in covering))
    rare = {core.sites[r.bit_length()-1] for core,(r,_) in zip(M.source.cores,M.local)}
    free = {}
    for w in base:
        assert not literal_score(C,w)
        for i in w.keys()-rare-free.keys():
            v = w.copy()
            v[i] ^= 1
            if not literal_score(C,v):
                free[i] = v
    return base,free


def verify(C,J,M,expected):
    base,free = lift(C,M,J)
    ws = base+list(free.values())
    assert len(list(independent(ws)))==len(ws)
    assert all(not literal_score(C,w) for w in ws)
    assert set(free)==expected
    assert len(base)==len(list(independent(M.old_word(t) for t in J)))
    return len(J),len(base),len(free),len(ws)


def small():
    g = Random(134)
    A = [list(range(16))*2 for _ in range(3)]
    for a in A:
        g.shuffle(a)
    T = list(zip(*A))+[(i,i,i) for i in range(16)]
    g.shuffle(T)
    assert T[7]==(15,3,4) and T[42]==(15,15,15)
    return T


def run(T,indices):
    q = len(T)//3
    for seed in (37,38):
        C,key = transformed(printed_rows(q,T),Random(seed))
        M = RainbowSource(C)
        J = all_covers(M)
        pos = {v:i for i,core in enumerate(M.source.cores) for v in core.sites}
        for ix,count in [(None,sum(k for _,k in indices)),*indices]:
            kept = [j for j in J if ix is None or pos[abs(key[3*ix+1])] in j]
            assert len(kept)==count
            # Compare the observed flips with the cyclic bit rule in
            # producer coordinates, consulted only after solving.
            expected = set()
            for i,(_,_,c) in enumerate(T):
                group = [j for j,t in enumerate(T) if t[2]==c]
                nxt = group[(group.index(i)+1)%3]
                if any(pos[abs(key[3*i+1])] not in j for j in kept):
                    expected.add(abs(key[3*i+3]))
                if any(pos[abs(key[3*nxt+1])] in j for j in kept):
                    expected.add(abs(key[3*i+2]))
            print(q,len(C),seed,ix,verify(C,kept,M,expected),flush=True)


if __name__=='__main__':
    legal = [(a,b,c) for a,b,c in product((0,1),repeat=3) if (b or c) and (a or c)]
    assert len(legal)==5
    run(small(),[(7,0),(42,1)])
    run(triples(),[(0,13),(1,0),(2,22)])
