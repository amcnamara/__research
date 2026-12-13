"""Forward the actual chosen labels to both field tests, then recover token bounds.

The fast comparison gives the parser ternary exclusions on true-literal
coordinates in addition to the sparse binary generator. This alphabet
shortcut is a test aid, not a substitute for the general moment entry.
"""

from itertools import product
from random import Random
from math import comb

from check_shuffled_diagonal_supports_of_shared_demands import shuffled, pairs
from check_one_numbered_demand_support_by_two_independent_eliminations import reader, tell
from check_the_same_integer_on_two_numbered_charge_graphs import necessary
from modular_transport_from_three_diagonal_bits import record
from numbered_token_components_across_distinct_demand_sites import recover, orientations
from shared_integer_from_numbered_cubic_tables import Space, totals
from shuffled_diagonal_supports_of_shared_demands import from_pairs
from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from two_injections_for_growing_cubic_charge_demands import Injections

BITS = tuple(product(range(2),repeat=3))


def make(p,trial,seed):
    perm,stream = shuffled(p,trial,seed)
    t = {}
    for s,g in necessary(p.rows,trial).items():
        record(t,tuple(perm[i] for i in s),g)
    return p.L,stream,t,perm


def solve(length,stream,tables):
    proposal = from_pairs(pairs(stream))
    ids, = proposal.choices()
    groups = proposal.isolated or proposal.repeated
    assert all(i==a[0] for i,(a,b) in zip(ids,groups,strict=True))
    # Signed 3033 comparator on the ternary exclusions. Its IDs must be
    # positive, so shift by one uniformly, also on the singleton pin.
    pin = {}
    rows = []
    for key,g in tables.items():
        if len(key)==1:
            (v,), = g
            pin[key[0]+1] = v
        else:
            assert len(key)==3
            for value in set(BITS)-g:
                rows.append(tuple(sorted(-(i+1) if bit else i+1
                                         for i,bit in zip(key,value,strict=True))))
    Random(4221).shuffle(rows)
    equations,pad,_ = reader(rows)
    known = tell(rows,{**pin,**dict.fromkeys(pad,0)})
    aliases = []
    for a,b in groups:
        aliases.append((a[0],b[0],True))
        for side in (a,b):
            aliases.extend((side[0],v,False) for v in side[1:])
    for v,w,rev in aliases:
        record(tables,(v,w),((0,1),(1,0)) if rev else ((0,0),(1,1)))

    projections = {}
    for q,(equation,_) in equations.items():
        field = Space(q,retain=ids)
        for u,v,rev in aliases:
            field.add({(u,):1,(v,):1 if rev else -1,():-int(rev)})
        field.add({() if j==-1 else (j-1,):w for j,w in equation.items()})
        for j,v in known.items():
            field.add({(j-1,):1,():-v})
        projections[q] = field.signed(ids)
    if not all(projections.values()):
        return projections
    signs = projections[3][0]
    assert signs==projections[5][0]
    literals = tuple((i,int(s==1)) for i,s in zip(ids,signs,strict=True))
    values = totals(len(ids),projections)
    stats = {}
    bounds = 0,len(ids)
    if proposal.repeated:
        proof = recover(tables,literals,length,stats)
        assert proof is not None
        bounds = proof.bounds
        # Compare with the independent token-only signs after both projections.
        assert orientations(tables,ids)==(literals,)
    joint = [x for x in values if bounds[0]<=x<=bounds[1]]
    return ids,groups,projections,values,bounds,joint,stats


def check(p,trial,seed=276373):
    length,stream,tables,perm = make(p,trial,seed)
    ids,groups,spec,values,bounds,joint,stats = solve(length,stream,tables)
    # Only now open the correspondence and the producer's hidden controls.
    inv = {v:j for j,v in enumerate(perm[:2*p.n])}
    old = []
    for a,b in groups:
        u, = [inv[i] for i in a if i in inv]
        v, = [inv[i] for i in b if i in inv]
        assert u^v==1
        old.append((u//2+1,u%2))
    k = getattr(p,"size",0)
    n = len(ids)
    assert sorted(u for u,v in old)==list(range(6,p.last))
    assert all(len(a)==len(b)==k+1 for a,b in groups)
    flip = 1-old[0][1]
    for q,(orientation,r) in spec.items():
        assert orientation==tuple(1 if bit==old[0][1] else -1 for v,bit in old)
        assert r==(n+trial+p.k if flip else -trial-p.k)%q
    # The old stride-two search cannot hit even an alternative set of
    # copies of these same events on this permutation.
    sites = {v for a,b in groups for v in (*a,*b)}
    assert not any(all(i+2*j in sites for j in range(n)) for i in sites)
    assert bounds==(k,n-k)
    assert bool(joint)==(trial==p.k or n==14)
    counts = [sum(comb(n,v) for v in range(k,n-k+1) if v%q==spec[q][1]) for q in (3,5)]
    counts.append(sum(comb(n,v) for v in joint))
    if trial!=p.k:
        if n==13:
            assert counts==[2730,1430,0]
        if n==14:
            assert joint==[14*(1-flip)] and counts[-1]==1
    if k==15 and seed==276373:
        assert ids[:3]==(1075,2277,2823) and old[0]==(18,0)
        assert sum(i not in inv for i in ids)==41 and spec[3][0].count(-1)==19
        assert stats["incident"]==1290 and stats["conflicts"]==27090
        if (p.k,trial)==(0,0):
            assert values==[13,28,43] and joint==[28]
        if p.k!=trial:
            assert values==[14,29] and joint==[]
    print(length,p.k,trial,seed,"first",ids[0],old[0],"size",n,"record reps",
          sum(i not in inv for i in ids),"flips",spec[3][0].count(-1),
          "residues",spec[3][1],spec[5][1],"range",bounds,
          "survivors",values,joint,"assignments",counts,"stats",stats,flush=True)


def unmatched():
    # Same redirection as the independent literal comparison. Keep the
    # number of clauses and every name. Only ten ternary corners change.
    p = Demands(0)
    old = {i for (q,_),g in p.real.items() if q==5 for i in g}
    fresh = p.frees[0][0][0]
    changed = 0
    for j,row in enumerate(p.rows):
        if 6 in map(abs,row) and any(-x in old for x in row):
            p.rows[j] = tuple(fresh if x==6 else -fresh if x==-6 else x for x in row)
            changed += 1
    assert changed==10
    length,stream,tables,_ = make(p,1,276373)
    projected = solve(length,stream,tables)
    assert projected[3] and projected[5] is None
    print("mismatched supports",changed,projected)


def raw():
    import numpy as np
    from check_prescribed_cubic_moments_from_written_matrix_rows import (
        small_layout, rows_of, syndrome, cube,
    )
    from shuffled_diagonal_supports_of_shared_demands import read
    m,_ = small_layout()
    rows = rows_of(m)
    answers = []
    for u,toggle in product(range(4),range(2)):
        word = np.frombuffer(m.lift(cube(2,u)),dtype=np.uint8).copy()
        word[m.marker] ^= toggle
        rhs = syndrome(rows,word)
        log = {}
        got = read(rows,rhs,m.marker,m.t,log)
        assert set(log)=={("miniature",)}
        assert got==word[m.marker]
        answers.append((got,log["miniature",][1-got].get("reason")))
    assert read(rows,rhs,m.marker,m.t+1,{}) is None
    bad = rows.copy()
    bad[0,0] = bad[0,1]
    assert read(bad,rhs,m.marker,m.t,{}) is None
    bad[0,0] = next(i for i in range(4) if i not in rows[0])
    assert read(bad,rhs,m.marker,m.t,{}) is None
    print("miniature",len(rows),m.t,answers)


if __name__=="__main__":
    raw()
    unmatched()
    for sign,bit in product(range(2),repeat=2):
        for size in (None,14):
            check(Demands(sign,spread=size),bit)
        check(Injections(sign),bit)
    for bit in range(2):
        check(Injections(0,30),bit)
