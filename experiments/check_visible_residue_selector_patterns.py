"""Literal checks for role-dependent visible charts, affine changes and repaired work."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from native_loss_after_pin_reversal import trailing_rows
from sampler_cut_mixtures import mgg_edges
from transposing_a_strict_selector_majority import gate_loss
from visible_residue_selector_patterns import (
    CELLS, CROSS, cut_saving, finite_change, label, minority, move, neighbors,
    parent_obstruction, repaired_work, strict_tables)


def flags(r,c,side):
    return (int(r >= side//2), int((r+2*c)%side >= side//2), int((r-2*c)%side >= side//2))


def physical_roles():
    pairs = strict_tables()
    masks = {p for p,q in pairs if p == q}
    small = {0,3,9,11,18,19,24,25,26,27}
    assert len(pairs) == 20 and masks == small | {511^x for x in small}
    assert {p for p in masks if p & CROSS == CROSS} == {511^x for x in small}
    side = 72
    locations = {}
    for r,c in product(range(side),repeat=2):
        ns = neighbors((r,c),side)
        if ((r,c) in ns or len(set(ns)) != 8 or
                any((move((r,c),0,0,sign,side)[0] >= side//2) !=
                    (move((r,c),0,1,sign,side)[0] >= side//2) for sign in (-1,1))):
            continue
        locations[r%3,c%3,flags(r,c,side)] = (r,c)
    assert len(locations) == 72
    typed = []
    for x in locations.values():
        def index(site):
            return 9*(site[0]>=side//2)+3*(site[0]%3)+site[1]%3
        typed.append((index(x),tuple(map(index,neighbors(x,side)))))
    # Bit slicing compares all 262,144 distinct assignments on the literal representatives.
    all_bits = (1 << (1 << 18))-1
    bits = [all_bits//((1 << (1 << j))+1) << (1 << j) for j in range(18)]
    active = all_bits
    for own, neighbors_typed in typed:
        at_least = [all_bits]+[0]*5
        for j in neighbors_typed:
            agree = all_bits ^ (bits[own]^bits[j])
            for k in range(5,0,-1):
                at_least[k] |= agree & at_least[k-1]
        active &= at_least[5]
    assert active == sum(1 << (p+512*q) for p,q in pairs)
    return len(typed)*(1 << 18)


def graph_changes():
    checks = 0
    for side in (0,600,1200,1800):
        graph_side = side or None
        for mask,_ in strict_tables():
            small = minority(mask)
            if small.bit_count() not in (2,3):
                continue
            roots = [(r,c) for r,c in CELLS if label(small,(r,c)) and
                     (small.bit_count()==2 or label(small,(r,1-c)) and label(small,(1-r,c)))]
            r,c = roots[0]
            for base_r,base_c in ((648,135),(345,384),(219,93),(327,111)):
                root = (base_r+r,base_c+c)
                if side:
                    root = (root[0]%side,root[1]%side)
                for n in (6,8,11):
                    changed = finite_change(mask,root,n,graph_side)
                    expected = 2*n if small.bit_count()==2 else 12*n
                    if len(changed) != expected:
                        assert side
                        continue
                    assert {label(small,x) for x in changed} == {1}
                    saving = 2*(n-2 if small.bit_count()==2 else n-5)
                    assert cut_saving(mask,changed,graph_side) >= saving
                    if side:
                        mate = {((r+side//2)%side,c) for r,c in changed}
                        if mate.isdisjoint(changed):
                            assert cut_saving(mask,changed|mate,side) >= 2*saving
                    checks += len(changed)*8
    # A literal edge list with loop removal and parallel occurrences independently prices a change.
    side = 72
    edges = mgg_edges(side)
    for mask in (3,9,11,18,19,24,25,26):
        r,c = next((r,c) for r,c in CELLS if label(mask,(r,c)) and
                   (mask.bit_count()==2 or label(mask,(r,1-c)) and label(mask,(1-r,c))))
        change = finite_change(mask,(3+r,15+c),8,side)
        packed = {r*side+c for r,c in change}
        old = [label(mask,divmod(x,side)) for x in range(side*side)]
        new = [value^(x in packed) for x,value in enumerate(old)]
        assert sum((old[i]^old[j])-(new[i]^new[j]) for i,j in edges) == cut_saving(mask,change,side)
        checks += len(edges)
    return checks


def work_loss(selectors,raw,gates,rewards):
    pin = sum(b and not t for b,t in zip(raw,selectors))
    reward = sum(y and not t for y,t in zip(rewards,selectors*2))
    guards = sum(gate_loss(t,raw[i],(raw[j],raw[k]),g)
                 for t,(i,j,k),g in zip(selectors,trailing_rows(len(raw)),gates))
    return pin+reward+guards


def native_work():
    checks = 0
    for length in (3,6,9):
        for mask,_ in strict_tables():
            for r in range(3):
                sel = [label(mask,(r,c)) for c in range(length)]
                for raw in product(range(2),repeat=length):
                    false = [int(not any(raw[(i+j)%length] for j in range(3))) for i in range(length)]
                    failures = sum(f*t for f,t in zip(false,sel))
                    pins = sum(x*(1-t) for x,t in zip(raw,sel))
                    if mask & CROSS == CROSS:
                        assert sum(false) <= 3*failures+2*pins
                    if not any(sel):
                        assert sum(false) >= length-3*pins
                    checks += length
    rng = Random(27517)
    for n in (3,6,12,48):
        words = list(product(range(2),repeat=n)) if n==3 else []
        def bits():
            return [rng.randrange(2) for _ in range(n)]
        for _ in range(256):
            sel,raw,gates = bits(),bits(),bits()
            rewards = bits()+bits()
            for changed in (set(),{rng.randrange(n)},{i for i,b in enumerate(bits()) if b},set(range(n))):
                out = repaired_work(sel,changed,raw,gates,rewards)
                assert work_loss(*out) <= work_loss(sel,raw,gates,rewards)
                checks += n
        for sel,raw,gates in product(words,repeat=3):
            for flip in words:
                rewards = [1]*6
                changed = {i for i,x in enumerate(flip) if x}
                assert work_loss(*repaired_work(list(sel),changed,raw,gates,rewards)) <= work_loss(list(sel),raw,gates,rewards)
                checks += n
    return checks


def main():
    print("Literal half-dependent star tests",physical_roles())
    print("Affine and finite toggled edge incidences",graph_changes())
    print("Signed work and consecutive-clause comparisons",native_work())
    print("Complete two-generation parent tests",parent_obstruction())
    assert 2**(32*96) * F(1,2**1000)**(2*6*3) < F(1,1 << 1000)
    print("Physical cost bound applies with the weaker auxiliary check at lambda <= 2^-1000")


if __name__ == "__main__":
    main()
