"""Literal controls for total mixed derivatives, switched minimization and private chains."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
from random import Random

import networkx as nx

from check_local_word_lists_at_balanced_pivots import forbidden_corner
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from minimizing_planar_fano_bands import Factor
from reconciling_local_words_at_balanced_pivots import distinct_component_slots
from small_components_of_the_balanced_exterior import ExteriorComponents, native_word
from switching_the_total_loss_of_pivot_tables import (
    chain_minimum, expose_failed_rows, local_tables, minimize_received, mixed_ranges, native_switched_word,
    positive_curvatures, subdivide_nonzero_components, switching_bits)


def algebra_controls():
    rng = Random(916)
    comparisons = switches = steps = 0
    for n in range(2,8):
        pivots = tuple(range(1,n+1))
        for _ in range(20):
            tables = {}
            for i in range(2*n):
                sites = tuple(sorted(rng.sample(pivots,rng.randint(1,min(4,n)))))
                tables[i] = Factor(sites, {x:rng.randrange(4) for x in product((0,1), repeat=len(sites))})
            ranges = mixed_ranges(tables,2*n)
            values = {x:sum(f.value(dict(zip(pivots,x))) for f in tables.values())
                      for x in product((0,1),repeat=n)}
            for j,k in combinations(range(n),2):
                local = []
                for x in values:
                    if x[j] or x[k]:
                        continue
                    y = list(x)
                    y[j] = 1
                    first = values[tuple(y)]
                    y[k] = 1
                    both = values[tuple(y)]
                    y[j] = 0
                    local.append(values[x]+both-first-values[tuple(y)])
                assert ranges.get((j+1,k+1),(0,0)) == (min(local),max(local))
                comparisons += len(local)
            gauge = switching_bits(pivots,ranges)
            penalty = positive_curvatures(ranges,gauge)
            feasible = False
            for x in values:
                feasible |= not positive_curvatures(ranges,dict(zip(pivots,x)))
                switches += 1
            assert (not penalty) == feasible
            losses = {}
            for x, base in values.items():
                cut = sum(b for (p,q), b in penalty.items() if x[p-1]^x[q-1]^gauge[p]^gauge[q])
                losses[x] = 2*base+cut
            best, cost, count = chain_minimum(tables,gauge,penalty,6*n)
            assert cost == min(losses.values()) == losses[tuple(best[p] for p in pivots)]
            assert 2*values[tuple(best[p] for p in pivots)] <= 2*min(values.values())+sum(penalty.values())
            steps += count
    return comparisons, switches, steps


def corner_packet(variables, corner, fresh):
    pairs = ((0,1),(2,3),(0,2),(1,3),(0,3),(1,2))
    return [(variables[i//2]*(-1 if corner[i//2] else 1),
             (fresh+a)*(-1 if i >= 4 else 1),(fresh+b)*(-1 if i >= 4 else 1))
            for i,(a,b) in enumerate(pairs)]


def make_rows(specs):
    pivots = {p for variables,_ in specs for p in variables}
    fresh = max(pivots)+1
    rows = []
    for variables,corner in specs:
        rows.extend(corner_packet(variables,corner,fresh))
        fresh += 4
    return pad(rows,sorted(pivots),fresh)


def packet_costs():
    exact = 0
    for corner in product((0,1),repeat=3):
        packet = corner_packet((1,2,3),corner,4)
        for pins in product((0,1),repeat=3):
            costs = []
            for ext in product((0,1),repeat=4):
                bits = dict(enumerate(pins+ext,1))
                costs.append(literal_score(packet,bits))
                exact += len(packet)
            assert min(costs) == int(corner == pins)
    # A single actual component whose mixed derivative reverses sign with the pins.
    rows = corner_packet((1,2,3),(0,0,0),5)+corner_packet((1,2,3),(0,1,1),9)
    rows.append((4,5,9))
    model = ExteriorComponents(pad(rows,range(1,5),13))
    tabs = local_tables(model,12)
    assert len(tabs) == 1 and mixed_ranges(tabs,6)[1,2] == (-1,1)
    return exact


def torus_specs(side):
    size = side*side
    specs = []
    for slab,i,j in product(range(2),range(side),range(side)):
        tail = 1+slab*size+i*side+j
        east = 1+slab*size+i*side+(j+1)%side
        north = 1+slab*size+((i+1)%side)*side+j
        specs.extend(((tail,east,north),corner) for corner in ((1,0,0),(1,0,1),(1,1,0)))
    fresh = 2*size+1
    def pair(p,q,wrong):
        nonlocal fresh
        specs.extend(((p,q,fresh),wrong+(bit,)) for bit in (0,1))
        fresh += 1
    for slab in (0,1):
        pin,aux,other = fresh,fresh+1,fresh+2
        fresh += 3
        specs.extend(((pin,aux,other),(1-slab,x,y)) for x,y in product((0,1),repeat=2))
        site = 1+slab*size
        pair(pin,site,(0,1))
        pair(pin,site,(1,0))
    pair(2,size+2,(1,0))
    return specs


def named_tests():
    rng = Random(519)
    results = []
    for side in (3,5,8):
        specs = torus_specs(side)
        rows = make_rows(specs)
        model = ExteriorComponents(rows)
        assert nx.is_connected(model.interaction) and not nx.check_planarity(model.interaction)[0]
        tables = local_tables(model,7)
        assert len(tables) == len(specs)
        for t in tables.values():
            bounds = mixed_ranges({0:t},1)
            assert positive_curvatures(bounds,switching_bits(t.sites,bounds))
        received, names = transformed(rows,rng)
        answer = minimize_received(received,7,10)
        assert not answer.curvatures and answer.loss == literal_score(received,answer.word) == 0
        assert answer.twice_corrected_minimum == 0
        for v in range(1,2*side*side+1):
            assert answer.word[abs(names[v])]^(names[v] < 0) == (v>side*side)
        measured = mixed_ranges(tables,10)
        # A nonzero third derivative of the SUM on one old directed triple.
        a,b,c = specs[0][0]
        old = dict.fromkeys(model.pivots,0)
        third = 0
        for x in product((0,1),repeat=3):
            old.update(zip((a,b,c),x))
            third += (-1)**(3-sum(x))*sum(f.value(old) for f in tables.values())
        assert third == -1 and max(high for _,high in measured.values()) <= 0
        native = 0
        if side == 3:
            for decorated in (False,True):
                clauses = [r for part in print_native(received,decorated)[2] for r in part]
                shuffled,_ = transformed(clauses,rng)
                result,word = native_switched_word(shuffled,7,10)
                assert result.loss == literal_score(shuffled,word) == 0
                native += len(shuffled)
        results.append((side,len(rows),len(tables),answer.iterations,native))
    return results


def deletion_and_approximation():
    rng = Random(715)
    vars_ = (1,2,3)
    # Four proper K4 charges with a frustrated face and a nonzero unrestricted optimum
    # after adding one full constant bank. The constant bank has private pivot names.
    specs = [(vars_,corner) for corner in ((0,0,0),(0,0,1),(0,1,1),(1,1,1))]
    specs.extend(((4,5,6),corner) for corner in product((0,1),repeat=3))
    rows = make_rows(specs)
    model = ExteriorComponents(rows)
    tabs = local_tables(model,7)
    truth = min(sum(f.value(dict(enumerate(bits,1))) for f in tabs.values())
                for bits in product((0,1),repeat=6))
    assert truth == 1
    seen = 0
    for _ in range(24):
        omit = rng.sample(sorted(tabs),rng.randrange(4))
        ans = minimize_received(rows,7,4,omit=omit)
        assert ans.loss == literal_score(rows,ans.word)
        assert 4*(ans.loss-truth) <= 2*sum(ans.curvatures.values()) + ans.active_dropped
        assert ans.active_dropped <= ans.dropped_rows
        seen += len(rows)
    auto = minimize_received(rows,7,4,max_extra_omissions=2)
    price = auto.dropped_rows + 2*sum(auto.curvatures.values())
    for size in range(3):
        for chosen in combinations(tabs,size):
            terms = {c:f for c,f in tabs.items() if c not in chosen}
            bounds = mixed_ranges(terms,4)
            correction = positive_curvatures(bounds,switching_bits(model.pivots,bounds))
            assert price <= 6*size + 2*sum(correction.values())
    return seen


def chain_faces():
    rng = Random(198)
    rows,_ = forbidden_corner(3)
    expanded,records = subdivide_nonzero_components(rows)
    assert len(records) == 1
    _,signed,marked = records[0]
    assert len(marked) == 8 and len(expanded) == len(rows)+30*len(marked)
    model = ExteriorComponents(expanded)
    assert distinct_component_slots(model) and nx.is_connected(model.interaction)
    group = next(c for c in model.sites if len(model.by_component[c]) == len(signed)+len(marked))
    active_rows = model.by_component[group]
    hits = {}
    for values in product((0,1),repeat=len(marked)):
        fixed = {abs(p):int(p<0) for p in signed} | dict(zip(marked,values))
        clauses = [(a,b) for p,a,b in active_rows if fixed[abs(p)] == (p < 0)]
        ok = named_two_sat(model.sites[group],clauses)
        assert (ok is None) == (not any(values))
        if ok is None:
            assert named_two_sat(model.sites[group],clauses[:-1]) is not None
        hits[values] = int(ok is None)
    for i,j in combinations(range(len(marked)),2):
        total = 0
        for a,b in product((0,1),repeat=2):
            values = [0]*len(marked)
            values[i],values[j] = a,b
            total += (1 if a == b else -1)*hits[tuple(values)]
        assert total == 1
    floor = min(comb(i,2)+comb(8-i,2) for i in range(9))
    assert floor == 12
    for m in range(1,1025):
        for target in (1,2,7):
            k = 2*(isqrt(target*m-1)+2)
            assert min(comb(j,2)+comb(k-j,2) for j in range(k+1)) >= target*m
    native = 0
    for decorated in (False,True):
        physical = [r for packet in print_native(expanded,decorated)[2] for r in packet]
        shuffled,permutation = transformed(physical,rng)
        for remove in (None,marked[0],marked[-1]):
            fixed = {abs(p):int(p<0) for p in signed} | {p:int(p==remove) for p in marked}
            names = {abs(permutation[p]):v^(permutation[p]<0) for p,v in fixed.items()}
            cost,word,_ = native_word(shuffled,13,pivots=names)
            assert cost == int(remove is None) == literal_score(shuffled,word)
            native += len(shuffled)
    return len(hits),floor,3072,native


def jensen_controls():
    rng = Random(611)
    _,main = forbidden_corner(3)
    sites = sorted({abs(v) for _,a,b in main for v in (a,b)})
    pivots = [p for p,_,_ in main]
    base = []
    for x in product((0,1),repeat=len(sites)):
        word = dict(zip(sites,x))
        z = tuple(int(word[abs(a)] == (a<0) and word[abs(b)] == (b<0)) for _,a,b in main)
        assert literal_score(main,word|dict(zip(pivots,z))) == 0
        base.append(z)
    assert all(4*sum(z[i] for z in base) == len(base) for i in range(len(pivots)))
    comparisons = sharp = 0
    for switch in product((0,1),repeat=len(pivots)):
        cube = list(product((0,1),repeat=len(pivots)))
        for _ in range(4):
            unary = [rng.randrange(-4,5) for _ in pivots]
            cuts = {(i,j):rng.randrange(5) for i,j in combinations(range(len(pivots)),2)}
            def sub(x):
                return sum(a*b for a,b in zip(unary,x))+sum(w*(x[i]^x[j]) for (i,j),w in cuts.items())
            summed = sum(sub(tuple(a^b for a,b in zip(z,switch))) for z in base)
            left = sub(cube[0])+2*sub(switch)+sub(cube[-1])
            assert 4*summed >= len(base)*left
            err = [sub(y)-int(y==switch) for y in cube]
            assert 4*(max(err)-min(err)) >= 2+int(cube[0]==switch)+int(cube[-1]==switch)
            comparisons += len(base)
    for k in range(1,12):
        for a in range(k+1):
            b = k-a
            ratio = 1-F(1,max(a,b))
            errors = []
            for x in product((0,1),repeat=k):
                up,down = sum(x[:a]),b-sum(x[a:])
                price = F(up*down,a*b) if a*b else F(up+down,k)
                target = int(up == a and down == b)
                errors.append(price-target)
                sharp += 1
            assert min(errors) == 0 and max(errors) == ratio
    return comparisons,sharp


def synchronized_face():
    from check_local_word_lists_at_balanced_pivots import signed_path
    rows = []
    for j in range(3):
        root = 7+5*j
        clauses = signed_path(3,root,root+1,True)+signed_path(3,root,root+3,False)
        rows.extend((p,a,b) for p,(a,b) in enumerate(clauses,1))
    pad(rows,range(1,7),22)
    out,pins,old,marks = expose_failed_rows(rows,11,3)
    assert old == 3 and len(out) == len(rows)+270 and len(marks) == 3
    model = ExteriorComponents(out)
    ts = local_tables(model,17)
    assert len(ts) == 3
    count = 0
    for z in product((0,1),repeat=9):
        full = pins|dict(zip((v for block in marks for v in block),z))
        price = sum(f.value(full) for f in ts.values())
        assert price == sum(not any(z[i:i+3]) for i in (0,3,6))
        count += 1
    rng = Random(6132)
    native = 0
    for decorated in (False,True):
        physical = [r for packet in print_native(out,decorated)[2] for r in packet]
        shuffled,permutation = transformed(physical,rng)
        for price in range(4):
            full = pins | {v:int(j >= price) for j,block in enumerate(marks) for v in block}
            fixed = {abs(permutation[v]): value^(permutation[v] < 0) for v,value in full.items()}
            cost,word,_ = native_word(shuffled,8,pivots=fixed)
            assert price == cost == literal_score(shuffled,word)
            native += len(shuffled)
    eta,delta = F(1,2**25),F(1,2**18)
    from balanced_pivot_degree_reduction import common_price
    gap = ((common_price(15,F(1,4))-80*eta)/(1+18*eta)-delta)/(1+90*delta)
    assert gap > F(9386,100000) and F(1,8)-9*eta > F(3,32)
    return count,native,float(gap)


if __name__ == "__main__":
    print("joint mixed differences, exhaustive switches and integer descent iterations",algebra_controls())
    print("literal tetrahedron scores and the two-sign mixed table",packet_costs())
    print("measured deletion and correction row scores",deletion_and_approximation())
    print("private chain faces, correction floor, size budgets and pinned native rows",chain_faces())
    print("feasible Jensen atoms and sharp single-corner approximation cells",jensen_controls())
    print("common-boundary faces, native rows and remaining far fraction",synchronized_face())
    print("torus side, raw rows, positive tables, iterations and native scores",named_tests())
