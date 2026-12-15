"""Recognize a compulsory choice after the extra rows were compiled as well."""
from collections import Counter
from itertools import combinations
from rainbow_matchings_in_the_compact_sat_source import RainbowSource
from reading_the_frozen_tiles_without_the_original_triple_order import Fold
from forcing_every_surviving_triple_in_the_twisted_colouring import tests


def restore(F):
    counts = Counter(i for J in F.rows for i in J)
    new = {i for i,k in counts.items() if k==2}
    pin = {i for i,k in counts.items() if k==6}
    if len(new)!=3 or len(pin)!=1:
        raise ValueError("no single positive trial")
    a, = pin
    added = {tuple(sorted((a,b,c))) for b,c in combinations(new,2)}
    if {J for J in F.rows if new.intersection(J)}!=added:
        raise ValueError("wrong trial rows")
    live = sorted(counts.keys()-new)
    index = {v:i for i,v in enumerate(live)}
    clean = sorted(tuple(index[i] for i in J) for J in F.rows if J not in added)
    tab = [[None]*3 for _ in live]
    palette = [dict() for _ in range(3)]
    for y,c in F.tags.items():
        known = {F.inc[x] for x in F.links[y]}
        if len(known)==1:
            J, = known
            if J not in added:
                tab[index[F.owner[y]]][c] = palette[c].setdefault(J,len(palette[c]))
    T = list(map(tuple,tab))
    if any(None in row for row in T) or any(len(P)*3!=len(T) for P in palette):
        raise ValueError("unfilled")
    if clean!=sorted(map(tuple,tests(T))):
        raise ValueError("invalid rows")
    return T,index[a],live


def read(C,backend):
    M = RainbowSource(C)
    F = Fold(M.triples)
    T,pin,live = restore(F)
    ans = backend(T,pin)
    if ans is None or ans is False:
        return ans
    assert pin in ans
    U = F.lift({live[i] for i in ans})
    W = M.old_word(U,pay=False)
    assert all(any(W[abs(a)]==int(a>0) for a in row) for row in C)
    return W
