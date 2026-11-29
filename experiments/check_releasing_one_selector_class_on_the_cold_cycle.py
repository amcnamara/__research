"""Check the free selector class on literal torus edges, gate clauses and finite color runs."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random

from congruence_classes_on_the_cold_selector_torus import origin_class, whole_cycle
from interior_selector_marginal import bridge, mul, private
from native_loss_after_pin_reversal import trailing_rows
from releasing_one_selector_class_on_the_cold_cycle import adjacent_cycles, limiting_loss, selector, zero_work_native
from sampler_cut_mixtures import mgg_edges
from transposing_a_strict_selector_majority import gate_loss
from visible_residue_selector_patterns import CROSS, label, move, neighbors


def graph_checks():
    rng = Random(37071)
    cases = edges = steps = 0
    for p, m in ((3,12), (5,12), (7,12), (5,60)):
        side = p*m
        core = origin_class(side, m)
        printed = mgg_edges(side)
        h = [label(CROSS, divmod(i, side)) ^ (divmod(i, side) in core) for i in range(side**2)]
        baseline = sum(h[i]^h[j] for i,j in printed)
        for axis in (0, 1):
            cycles = adjacent_cycles(side, m, axis)
            region = set().union(*map(set, cycles))
            incident = [(i,j) for i,j in printed if divmod(i,side) in region or divmod(j,side) in region]
            for v in region:
                outside = [w for w in neighbors(v, side) if w not in region]
                assert len(outside) == 6 and sum(h[r*side+c] for r,c in outside) == 3
            ordered = [v for cycle in cycles for v in cycle]
            def price(selected):
                nonlocal cases, edges
                named = {r*side+c for r,c in selected}
                actual = sum((h[i]^h[j]^(i in named)^(j in named))-(h[i]^h[j]) for i,j in incident)
                walls = sum((v in selected) != (cycle[i-1] in selected) for cycle in cycles for i,v in enumerate(cycle))
                assert actual == walls
                cases += 1
                edges += len(incident)
                return actual
            masks = range(1 << len(ordered)) if p == 3 else [rng.getrandbits(len(ordered)) for _ in range(40)]
            for mask in masks:
                price({v for j,v in enumerate(ordered) if mask >> j & 1})
            sweep = [price(set(ordered[:i])) for i in range(len(ordered)+1)]
            assert sweep[0] == sweep[-1] == 0 and max(sweep) == 2
            steps += len(ordered)
            final = [b ^ (divmod(i,side) in region) for i,b in enumerate(h)]
            assert sum(final[i]^final[j] for i,j in printed) == baseline
            edges += len(printed)
    return cases, edges, steps


def gate_checks():
    thermal = F(1, 64)
    rows = trailing_rows(30)
    candidate = (1,0,0,1,0,0)
    tested = comparisons = literal = 0
    for exterior in product(range(2), repeat=4):
        good, weights = set(), {}
        for bits in product(range(2), repeat=6):
            raw = dict(zip(range(6,16), (*exterior[:2], *bits, *exterior[2:])))
            pins = bits[1]+bits[2]
            defects = pins
            value = thermal**pins
            for i in range(6,14):
                a,b,c = rows[i]
                active = int(i % 3 == 2)
                losses = [gate_loss(active,raw[a],(raw[b],raw[c]),g) for g in (0,1)]
                value *= sum(thermal**d for d in losses)
                defects += active*int(not any(raw[v] for v in rows[i]))
                literal += 10
            weights[bits] = value
            expected = bits[:3] == (1,0,0) and any(bits[3:])
            assert expected == (defects == 0)
            if expected:
                good.add(bits)
            tested += 1
        assert len(good) == 7 and min(weights[x] for x in good)*(1+thermal)**5 >= max(weights[x] for x in good)
        for bits, w in weights.items():
            if bits not in good:
                assert w <= 2*thermal*(1+thermal)**8*min(weights[x] for x in good)
                comparisons += 1
        assert sum(int(not any(bits[1:4])) + int(not any(bits[2:5])) for bits in good) == 4
        assert candidate in good
    return tested, comparisons, literal


def mixed_core_checks():
    rng = Random(65923)
    checks = 0
    for p in (2,3,5,7):
        side = 12*p
        core = sorted(origin_class(side,12))
        axes = [adjacent_cycles(side,12,axis) for axis in (0,1)]
        tips = [v for cycles in axes for cycle in cycles for v in cycle]
        vertices = core + tips
        index = {v:i for i,v in enumerate(vertices)}
        h = [label(CROSS,divmod(i,side)) for i in range(side**2)]
        incident = [(divmod(i,side),divmod(j,side),h[i]^h[j]) for i,j in mgg_edges(side)
                    if divmod(i,side) in index or divmod(j,side) in index]
        masks = range(1 << len(vertices)) if p == 2 else [rng.getrandbits(len(vertices)) for _ in range(100)]
        for mask in masks:
            active = {v for v,i in index.items() if mask >> i & 1}
            actual = sum((b^(i in active)^(j in active))-b for i,j,b in incident)
            inner = sum(move(v,axis,0,sign,side) not in active for v in core if v in active
                        for axis in (0,1) for sign in (-1,1))
            for axis, cycles in enumerate(axes):
                for cycle in cycles:
                    inner += sum((v in active)!=(cycle[i-1] in active) for i,v in enumerate(cycle))
                    inner += 2*sum(move(v,axis,1,-1,side) not in active for v in cycle if v in active)
            assert inner == actual
            checks += 1
    return checks


def trace_checks():
    # Two genuine adjacent pin/reward sites, six fixed exterior equality ports per site,
    # two fixed end selectors, a=J=1 and K=2. Pin both exterior endpoint colors.
    lam, rho = F(2559,2560), F(1024**2+2,1024**2-1)
    tables = {(b,k): mul(private(b),bridge(2,k)) for b,k in product((0,1),repeat=2)}
    cases = 0
    for left,right,x,y in product(range(2),repeat=4):
        masses = {}
        for a,b in product(range(2),repeat=2):
            links = [(left,a),(a,b),(b,right)] + [(u,v) for u in (a,b) for v in (0,1)*3]
            equality = [int(not v or w) for pair in links for v,w in (pair,pair[::-1])]
            totals = [[0]*3 for _ in range(3)]
            for g,j in product(range(2),repeat=2):
                body = equality + [int(a or not x),int(b or not y),int(a or not g),int(b or not j)]
                built = bridge(2,1)
                for i, value in enumerate(body):
                    built = mul(built,tables[value,i % 5 == 0])
                for i,k in product(range(3),repeat=2):
                    totals[i][k] += built[i][k]
            masses[a,b] = totals
        for (a,b), table in masses.items():
            k = (1-a)+(1-b)
            walls = (left^a)+(a^b)+(b^right)
            diff = walls-((1-left)+(1-right))
            bound = (((1+lam)/2)*rho**36)**k * lam**diff
            for i,j in product(range(3),repeat=2):
                assert table[i][j] <= bound*masses[1,1][i][j]
                cases += 1
    return cases


def partition_checks():
    cases = 0
    for m,p in ((12,3),(12,5),(24,3),(60,3)):
        side = m*p
        assert zero_work_native(side,m,{(0,0)}) == whole_cycle(side,m,True)
        for horizontal,vertical in product((False,True),repeat=2):
            changed = {(0,0)}
            if horizontal:
                changed.add((1,0))
            if vertical:
                changed.add((0,1))
            Z,missed = zero_work_native(side,m,changed)
            n = side**2//2
            # Each internal exceptional group has its exact independent first-one law.
            # End groups near the row seams and the half-turn may contribute O(side).
            assert Z > 0 and abs(F(missed,Z)-n*limiting_loss(m,horizontal,vertical)) <= 4*side
            cases += 1
    assert limiting_loss(60) < F(1,7000) < limiting_loss(60,vertical=True)
    assert limiting_loss(72,vertical=True) < F(1,7000) < limiting_loss(72,True,True)
    return cases


def fixed_strength_bounds():
    lam = F(1, 2**40)
    assert (1+lam)*F(101,100)**17 * 5 < 6
    assert F(101,100)**30 < F(1015,1000)**21
    R = (1+lam)**5 * F(1015,1000)
    dirty = (1+lam)**8 * F(101,100)**12
    assert 4/(7*R + 114*lam*dirty) > F(56,100)
    assert F(56,100)*F(99,100)/3600 > F(1,7000)
    assert F(56,100)*F(96,100)/3600 > F(1,7000)
    # ln(5/3) >= 2/5 by integrating 1/x; log(1+v) <= v.
    assert F(2,5)/200 - lam**3 > F(1,600)
    assert 4000*F(1,600) > 6 and sum(F(6)**i/factorial(i) for i in range(18)) > 400
    return R, dirty


def stopped_readouts():
    margin = F(1,250000)
    lam = F(1,2**40)
    assert F(34,100)/3600+1024*lam+2*margin < F(1,7000)
    assert F(56,100)/3600-2*margin > F(1,7000)
    assert F(56,100)*F(99,100)/3600-F(1,7000) > F(1,100000)
    profiles = []
    for changed in ({(0,0)}, {(0,0),(0,1)}):
        def bit(v):
            return selector(*v,60,changed)
        degrees = Counter(sum(bit(neighbor)==bit(v) for neighbor in neighbors(v))
                          for v in product(range(60),repeat=2))
        assert min(degrees) == 5 and sum(degrees.values()) == 3600
        profiles.append(dict(sorted(degrees.items())))
    return profiles


if __name__ == "__main__":
    print("Adjacent-class cut identities, native edges and single-bit sweep steps", graph_checks(), flush=True)
    print("Simultaneous partial core and two arbitrary adjacent classes", mixed_core_checks(), flush=True)
    print("Six-bit assignments, bad weight comparisons and printed gate scores", gate_checks(), flush=True)
    print("Conditional color-bridge comparisons with both exterior colors fixed", trace_checks(), flush=True)
    print("Full cyclic zero-work counts and native-loss totals", partition_checks(), flush=True)
    fixed_strength_bounds()
    print("Strict stopped-observation profiles in a full 60 by 60 period", stopped_readouts(), flush=True)
