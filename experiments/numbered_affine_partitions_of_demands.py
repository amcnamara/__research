"""Unordered sparse affine forms, pair exclusions and one marker form.

This numerical comparison expects the sparse incidence projection in
check_untyped_partition_demands_after_an_arbitrary_shuffle. For the
written-input theorem see diagonal_columns_and_zero_products_in_one_numbered_layout.
"""
from array import array
from collections import Counter, defaultdict
from itertools import combinations, product

from check_one_numbered_demand_support_by_two_independent_eliminations import tell
from check_shared_demand_supports_without_a_literal_chart import solve
from modular_transport_from_three_diagonal_bits import record


def covers(columns, rows):
    """Return the impossible corners in this one three-pair bucket."""
    # A whole seven-row bucket with one of each other corner has a
    # one-step certificate. Omitting further tests can only miss a cut.
    seen = {bits for _,bits in rows}
    if len(rows)==len(seen)==7:
        residue = set()
        for r,_ in rows:
            residue.symmetric_difference_update(columns[r])
        if residue=={0}:
            return set(product((0,1),repeat=3))-seen
    absent = set()
    for corner in product((0,1),repeat=3):
        basis = {}
        for r,bits in rows:
            if bits==corner:
                continue
            v = set(columns[r])
            while v:
                i = max(v)
                if not i:
                    absent.add(corner)
                    break
                if i not in basis:
                    basis[i] = v
                    break
                v.symmetric_difference_update(basis[i])
            if corner in absent:
                break
    return absent


def group(columns,zeros,marker):
    assert all(col==tuple(sorted(set(col))) and min(col,default=0)>=0 for col in columns)
    found = {v:i for i,v in enumerate(columns)}
    opposite = {}
    for i,col in enumerate(columns):
        key = col[1:] if col and col[0]==0 else (0,)+col
        if key in found:
            opposite[i] = found[key]
    assert all(opposite[j]==i for i,j in opposite.items())
    y = found[marker]
    assert y in opposite
    del found
    hits = array("q",[-1])*(3*len(columns))
    for packed in zeros:
        i,j = packed>>32,packed&0xffffffff
        assert 0<=i<len(columns) and 0<=j<len(columns) and i!=j
        if i in opposite:
            i,j = j,i
        if i in opposite or j not in opposite:
            continue
        pos = 3*i
        while pos<3*i+3 and hits[pos] not in (-1,j):
            pos += 1
        assert pos<3*i+3
        hits[pos] = j
    data = defaultdict(list)
    for i in range(len(columns)):
        if i not in opposite:
            assert hits[3*i+2]>=0
            ab = sorted((min(j,opposite[j]),int(j>opposite[j])) for j in hits[3*i:3*i+3])
            key = tuple(a for a,b in ab)
            assert len(set(key))==3
            data[key].append((i,tuple(b for a,b in ab)))
    corners = {s:covers(columns,r) for s,r in data.items()}
    assert all(corners.values())
    return y,opposite,data,corners


def orientation(y,opp,corners):
    """Find the tagged signs using only ordered pairs of triggering labels."""
    pads, = [s for s,g in corners.items() if len(g)==7]
    padval, = set(product((0,1),repeat=3))-corners[pads]
    side = {i:1-b for i,b in zip(pads,padval,strict=True)}
    side[min(y,opp[y])] = int(y<opp[y])
    multiplicity = Counter()
    high = Counter()
    for s,values in corners.items():
        if s==pads:
            continue
        for v in values:
            t = tuple(zip(s,v,strict=True))
            if set(s).isdisjoint(pads):
                multiplicity.update(combinations(t,2))
            else:
                high.update(t)
    for pair,count in multiplicity.items():
        if count>=2:
            for i,b in pair:
                assert side.setdefault(i,b)==b
    for (i,b),k in high.items():
        if i not in side and k>=8 and high[i,1-b]<8:
            side[i] = b
    # Extend from two known false inputs of an OR, excluding pad rows.
    pending = [tuple(zip(s,v,strict=True)) for s,g in corners.items()
               if set(s).isdisjoint(pads) for v in g if not all(i in side for i in s)]
    while True:
        n = len(side)
        for t in pending:
            if sum(i in side and b!=side[i] for i,b in t)==2:
                for i,b in t:
                    side.setdefault(i,b)
        if len(side)==n:
            break
    pos = {i:i if side.get(i,1) else opp[i] for i,j in opp.items() if i<j}
    return pads,pos


def packed(u,v,mask):
    assert 0<=u<1<<30 and 0<=v<1<<30
    return (u<<34)|(v<<4)|mask


def masks(fixed,opp,data,corners):
    for i,j in opp.items():
        if i<j and i not in fixed:
            yield packed(i,j,6)
    for s,items in data.items():
        active = [(r,b) for r,b in items if all(fixed.get(i,a)==a for i,a in zip(s,b))]
        # A cover certified for at least one corner contains some 1.
        # Each r implies all of its recorded assignments via product zeros.
        for r,b in active:
            for h,i in enumerate(s):
                if i not in fixed:
                    same = sum(t[h]==b[h] for _,t in active)
                    yield packed(r,i if b[h] else opp[i],9 if same==1 else 11)
        free = [i for i in range(3) if s[i] not in fixed]
        if len(free)==2:
            for b in corners[s]:
                if any(fixed.get(i,a)!=a for i,a in zip(s,b)):
                    continue
                u,v = (s[h] if b[h] else opp[s[h]] for h in free)
                yield packed(u,opp[v],11)
                yield packed(v,opp[u],11)


def exclusions(corners,opp):
    """Forbidden assignments in the original unlabeled physical coordinates."""
    return {tuple(sorted(i if v else opp[i] for i,v in zip(s,values)))
            for s,g in corners.items() for values in g}


def decode(length,y,opp,data,corners,pads,pos,bit):
    rows = []
    tables = {}
    for s,g in corners.items():
        t = tuple(pos[i] for i in s)
        absent = {tuple(z^int(i!=pos[i]) for i,z in zip(s,v)) for v in g}
        for v in absent:
            rows.append(tuple(sorted((-i-1 if z else i+1) for i,z in zip(t,v))))
        record(tables,t,set(product(range(2),repeat=3))-absent)
    assert pos[min(y,opp[y])]==y
    tables[(y,)] = {(bit,)}
    known = tell(rows,{y+1:bit,**{pos[i]+1:0 for i in pads}})
    fixed = {i:known[pos[i]+1]^int(pos[i]!=i) for i in pos if pos[i]+1 in known}
    return solve(length,masks(fixed,opp,data,corners),tables)


def compare(columns,zeros,marker):
    """Finite two-pin comparison with replay evidence. Failures are inconclusive."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled to validate the local grammar")
    y,opp,data,corners = group(columns,zeros,marker)
    pads,pos = orientation(y,opp,corners)
    cases = tuple(decode(len(columns),y,opp,data,corners,pads,pos,bit) for bit in (0,1))
    return cases,exclusions(corners,opp),len(opp)//2,len(corners)
