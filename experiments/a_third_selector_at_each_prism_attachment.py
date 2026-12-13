"""Realize an arbitrary signed 3-CNF by three-selector cells in one measured guard."""
from itertools import product
from math import prod

from check_two_selector_boundaries_in_a_prism_guard import (
    BoundaryPair,TwoEnds,cell,forward,truth)
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard


def encode(n,clauses):
    z = n+1
    rows = [(z,i) for i in range(1,n+1)]+[(-z,z+1),(-z-1,z+2),(-z-2,z)]
    for j,c in enumerate(clauses):
        assert len(c)==len(set(map(abs,c)))==3 and all(0<abs(v)<=n for v in c)
        start = n+3+9*j
        rows.extend(tuple((1 if t>0 else -1)*(start+abs(t)) for t in e) for e in cell())
        rows.extend((literal,start+3*i+1,start+3*i+2) for i,literal in enumerate(c))
    return n+3+9*len(clauses),tuple(rows)


def count(n,clauses):
    masks = truth(9,cell(),0)
    table = {v:sum(all(b or w>>(3*i)&3 for i,b in enumerate(v)) for w in masks)
             for v in product((0,1),repeat=3)}
    assert tuple(table.values())==(0,11,11,25,11,25,25,42)
    total = 0
    for word in product((0,1),repeat=n):
        weight = prod(table[tuple(int(word[abs(t)-1]==(t>0)) for t in c)] for c in clauses)
        total += (1+int(all(word)))*weight
    return total


if __name__=="__main__":
    original = tuple(tuple(t*j for j,t in enumerate(c,1)) for c in product((1,-1),repeat=3))
    for bad in (False,True):
        clauses = original if bad else ((-1,2,3),)+original[1:]
        N,rows = encode(3,clauses)
        W = count(3,clauses)
        assert bool(W)!=bad
        rec = forward(N,rows,bad)
        g = SignedGuard(rec,allow_rail_first=True)
        assert g.clauses==tuple(tuple(sorted(c,key=abs)) for c in rows)
        try:
            TwoEnds(g.clauses)
        except ValueError as err:
            assert "no accepted two-selector separation" in str(err)
        else:
            raise AssertionError("third endpoint overlooked")
        # At this finite size the prior small list still works.
        pair = BoundaryPair(rec)
        witness = next(pair.other.inputs(),None)
        assert bool(witness)==bool(W)
        if witness:
            assert not any(witness[:3])
            sel = pair.g.lift(pair.g.complete(witness))
            assert (rec.marker in sel)^rec.inverted
            assert all(len({rec.triples[i][j] for i in sel})==len(rec.triples)//3 for j in range(3))
        print("sign, primaries, clauses, labels, count, prior branch",bad,N,len(rows),len(rec.triples),
              W,type(pair.other).__name__,flush=True)
