"""Replay topology, local occupation and shell estimates for the cold scan."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from cold_native_port_histories import native_rows
from shear_returns_on_the_cold_selector_torus import (
    IDENTITY, component_return, consistently_lifts, edges, linear_step, pack_or_repair)
from visible_residue_selector_patterns import CROSS, cut_saving, label, move, neighbors, strict_tables


def assert_cycles(sites,side):
    cycles,separator = pack_or_repair(sites,side,F(1,16))
    remaining = set(sites)
    for cycle in cycles:
        names = [edge[0] for edge in cycle]
        assert len(set(names)) == len(names) and set(names) <= remaining
        matrix = IDENTITY
        for i,(u,v,axis,off,sign) in enumerate(cycle):
            assert v == names[(i+1)%len(names)] == move(u,axis,off,sign,side)
            matrix = linear_step(matrix,axis,sign)
        assert matrix != IDENTITY
        remaining.difference_update(names)
    assert len(separator) <= F(len(remaining),16)
    assert consistently_lifts(remaining-separator,side)
    return len(cycles),sum(map(len,cycles))


def topology():
    rng = Random(83519)
    comparisons = cuts = count = length = 0
    for side in (6,12,24,36):
        vertices = list(product(range(side),repeat=2))
        irregular = {v for v in vertices if len(list(edges(v,side))) != 8}
        banks = [set(), set(vertices)]+[{v for v in vertices if label(mask,v)} for mask in (27,CROSS)]
        for _ in range(14):
            numerator = rng.randrange(1,10)
            bank = {v for v in vertices if rng.randrange(10)<numerator}
            banks.append(bank)
        for sites in banks:
            k,ell = assert_cycles(sites,side)
            count,length = count+k,length+ell
            for mask in (27,CROSS):
                regular = sites-irregular
                cycles,separators = pack_or_repair(regular,side,F(1,16))
                removed = separators | {edge[0] for cycle in cycles for edge in cycle}
                cost = -cut_saving(mask,sites,side)
                assert 7*cost >= 2*len(sites)-58*(len(removed)+len(irregular & sites))
                clean = regular-removed
                assert 7*(-cut_saving(mask,clean,side)) >= 2*len(clean)
                if clean:
                    assert component_return(clean,min(clean),side)[0] == []
                cuts += 2
                comparisons += 8*(len(clean)+len(sites))
    return comparisons,cuts,count,length


def vote_controls():
    # A common field draw at both last refreshes gives H=-2/15 in expectation.
    theta = F(341,342)**2
    clean = (theta*(1-F(1,1 << 20)))**2
    lower = -F(2,15)*clean-(1-clean)
    upper = -F(2,15)*clean+(1-clean)
    assert lower > -F(4,25)+F(1,250) and upper < -F(1,10)-F(1,250)
    # exp(-a/(2*250^2)) <= 2^-floor(a/(2*250^2)).
    assert 36*F(1,1 << (591500000//(2*250**2))) < F(1,100)
    tests = 0
    for mask,_ in strict_tables():
        if mask in (0,511):
            continue
        margin = 6 if mask in (27,CROSS) else 5
        eligible = [v for v in product(range(3),repeat=2) if sum(label(mask,v)==label(mask,w)
                    for w in neighbors(v))==margin]
        assert eligible
        for v in eligible:
            bit = label(mask,v)
            pattern = [label(mask,x) for x in neighbors(v)]
            # Literal contribution to log W_h/W_other for all extremal pair exponents.
            for table in product((-F(4,25),-F(1,10)),repeat=8):
                advantage = sum(-s if b == bit else s for s,b in zip(table,pattern))
                assert advantage <= F(13,50)*margin-F(4,5)
                tests += 1
    for side in (24,48,96):
        raw = {(r,c) for r in range(side//2) for c in range(side)}
        for mask in (3,11,27,484,485,508):
            d = 6 if mask in (27,CROSS) else 5
            eligible = {v for v in raw if len(set(neighbors(v,side)))==8 and v not in neighbors(v,side)
                        and sum(label(mask,v)==label(mask,w) for w in neighbors(v,side))==d}
            used = set()
            for v in sorted(eligible):
                star = {v,*neighbors(v,side)}
                if star.isdisjoint(used):
                    used.update(star)
            assert len(used)//9 >= F(len(eligible),65)
    # Two-part clean shadow likelihood and the corrected cut shell use strict margins.
    assert 6*F(1,10)-2*F(4,25) == F(7,25)
    assert F(2,7)-F(58,7*200)>F(1,5)
    return tests


def printed_odds():
    checks = 0
    for side,J in ((12,3),(24,7),(36,20)):
        n = side*side//2
        _,rows = native_rows(n,13,J)
        incident = defaultdict(list)
        for row in rows:
            for name in row.controls:
                incident[name].append(row)
        for mask,_ in strict_tables():
            if mask in (0,511):
                continue
            selectors = {2*n+j:label(mask,divmod(j,side)) for j in range(2*n)}
            d = 6 if mask in (27,CROSS) else 5
            for j in range(1,n):
                root = divmod(j,side)
                ns = neighbors(root,side)
                if len(set(ns)) != 8 or root in ns or sum(label(mask,z)==label(mask,root) for z in ns)!=d:
                    continue
                name = 2*n+j
                local = {k:selectors[k] for r in incident[name] for k in r.controls if k in selectors}
                for x,y in product(range(2),repeat=2):
                    local[j],local[4*n+j] = x,y
                    counts = [0,0]
                    for row in incident[name]:
                        assert name in row.controls
                        before = tuple(local[k] for k in row.controls)
                        after = tuple(local[k]^(k==name) for k in row.controls)
                        if (before==row.forbidden) != (after==row.forbidden):
                            counts[before==row.forbidden] += row.copies
                    assert F(4,25)*counts[0]-F(1,10)*counts[1] <= 13*((F(13,50)*d-F(4,5))*J+F(8,25))
                    checks += 1
    return checks


if __name__ == "__main__":
    print("Actual incidences, cut inequalities, disjoint returns and cycle vertices",topology())
    print("Literal endpoint extrema on eligible chart stars",vote_controls())
    print("Named pin, reward and implication odds",printed_odds())
