"""Replay the free-spin reduction on complete signed rows, including two full 24-bit histograms."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_sat_loss_at_five_row_junctions import print_native
from programming_cuts_with_projective_point_pins import PinnedCut, sidon_names


def complete_histogram(law):
    """Sum the literal line score by the two-spin sum at each of twelve free twin pairs."""
    pairs = [tuple(zip(group[::2],group[1::2])) for group in law.groups]
    owner = {p:(i,k) for i,pairs_i in enumerate(pairs) for k,pair in enumerate(pairs_i) for p in pair}
    constants = 0
    linear = Counter()
    coupling = Counter()
    for line in law.geometry.lines:
        fixed = [law.pins[p] for p in line if p not in owner]
        free = sorted(owner[p] for p in line if p in owner)
        sign = 1-2*(sum(fixed)%2)
        if not free:
            constants += sign
        elif len(free)==1:
            linear[free[0]] += sign
        else:
            assert len(free)==2
            coupling[tuple(free)] += sign
    assert not any(linear.values())
    states = list(product((-2,0,2),repeat=law.modes))
    values = [[0]*len(states) for _ in pairs]
    for i in range(3):
        for u,st in enumerate(states):
            for k in range(law.modes):
                own = (i,k)
                assert coupling[own,own] == 1
                values[i][u] += (st[k]**2-2)//2
                for h in range(k+1,law.modes):
                    coefficient = coupling[own,(i,h)]
                    assert abs(coefficient)==4
                    values[i][u] += coefficient//4*st[k]*st[h]
    cross = {}
    for i,j in combinations(range(3),2):
        coeff = [[coupling[(i,k),(j,h)] for h in range(law.modes)] for k in range(law.modes)]
        assert all(abs(v)==4 for row in coeff for v in row)
        cross[i,j] = [[sum(coeff[k][h]//4*x*y for k,x in enumerate(a) for h,y in enumerate(b))
                       for b in states] for a in states]
    hist = Counter()
    mult = [1 << state.count(0) for state in states]
    for a,b in product(range(len(states)),repeat=2):
        partial = constants+values[0][a]+values[1][b]+cross[0,1][a][b]
        for c,v in enumerate(values[2]):
            score = partial+v+cross[0,2][a][c]+cross[1,2][b][c]
            hist[(len(law.geometry.lines)-score)//2] += mult[a]*mult[b]*mult[c]
    assert sum(hist.values()) == 1 << (law.vertices*law.length)
    return hist


def source_controls():
    rng = Random(5091)
    input_rows = inequalities = physical = 0
    results = []
    for edges in (((0,1),(1,2)),((0,1),(1,2),(0,2))):
        law = PinnedCut(3,edges)
        rows = law.geometry.raw_rows()
        hist = complete_histogram(law)
        optimum = max(law.cut_size(bits) for bits in product((0,1),repeat=3))
        assert min(hist)==law.baseline_loss-law.length**2*optimum
        for bits in product((0,1),repeat=3):
            word = law.coherent(bits)
            point = {p:word>>(p-1)&1 for p in range(1,law.geometry.order)}
            assert direct_loss(rows,point)==law.baseline_loss-law.length**2*law.cut_size(bits)
            input_rows += len(rows)
        for trial in range(1500):
            mask = law.baseline | sum(rng.randrange(2) << (p-1) for group in law.groups for p in group)
            cut = law.round_cut(mask)
            cost = law.loss(mask)
            assert hist[cost] and law.baseline_loss-law.length**2*law.cut_size(cut) <= cost
            if trial < 16:
                point = {p:mask>>(p-1)&1 for p in range(1,law.geometry.order)}
                assert direct_loss(rows,point)==cost
                input_rows += len(rows)
            inequalities += 1
        best = next(bits for bits in product((0,1),repeat=3) if law.cut_size(bits)==optimum)
        for dec in (False,True):
            complete = law.native_word(best,dec)
            _,_,blocks = print_native(rows,dec)
            assert all(complete[p]==v for p,v in law.pins.items())
            assert sum(direct_loss(block,complete) for block in blocks)==min(hist)
            physical += sum(map(len,blocks))
            _,u,fixed,contrast,count = law.physical_parameters(dec)
            assert u < Q(1,1<<244) and 1 > contrast > Q(1,8)
            tolerance = contrast*law.length**2/(4*count)
            for error in (-tolerance,tolerance):
                for raw_mean in (min(hist),min(hist)+Q(law.vertices*law.length,244)):
                    mean = (fixed+contrast*raw_mean)/count
                    assert law.cut_from_normalized_mean(mean+error,dec)==optimum
            # Absolute full count intervals for neighboring cut sizes are disjoint.
            assert (1 << (law.vertices*law.length+2))*u**law.length**2 < 1
        results.append((law.baseline_loss,min(hist),hist[min(hist)],len(hist),sum(hist.values())))
    return results,input_rows,inequalities,physical


def growing_controls():
    rng = Random(869)
    tests = 0
    for n in range(2,49):
        names = sidon_names(n)
        differences = [a^b for a,b in combinations(names,2)]
        assert len(set(differences)) == len(differences) and max(names)< n**3
        tests += len(differences)
    law = PinnedCut(5,[(0,1),(1,2),(2,0),(2,3),(3,4)])
    for _ in range(400):
        mask = law.baseline | sum(rng.randrange(2) << (p-1) for group in law.groups for p in group)
        cut = law.round_cut(mask)
        assert law.loss(mask)>=law.loss(law.coherent(cut))==law.baseline_loss-law.length**2*law.cut_size(cut)
    return tests,law.geometry.points,len(law.pins),400


if __name__ == "__main__":
    print("literal conditional histograms, original clauses, rounding inequalities, physical rows",source_controls(),flush=True)
    print("unique differences and larger connected cut rounding",growing_controls(),flush=True)
