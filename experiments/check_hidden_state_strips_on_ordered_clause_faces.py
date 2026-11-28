"""Literal pinned cold masses, gauges and long-strip counterexamples."""

from fractions import Fraction as F
from dataclasses import replace
from itertools import product
from math import prod

from check_ordinary_pairs_in_warm_syndrome_preparation import literal_counts
from check_ordered_clause_packets_on_planar_faces import bank_mass, literal_bank, print_groups
from check_planar_cold_clause_partition import pair_rows
from counted_boundaries_on_a_private_clause_cycle import BITS, IDENTITY, matrix_product
from hidden_state_strips_on_ordered_clause_faces import JunctionStripLaw, rank_one_fit
from planar_cold_clause_partition import COLD
from planar_face_spin_weights import (
    binary_log_floor, difference_values, optimal_face_orders, reorder_spin_values, repair_face, spin_values)


def cycle_source(kinds, *, directed=False, grid_side=0):
    n = len(kinds)
    path = tuple(range(1,n+2))
    edges = list(zip(path,(*path[1:],path[0])))
    fresh = n+2
    grid = [[0]*grid_side for _ in range(grid_side)]
    for i,j in product(range(grid_side),repeat=2):
        if i == j == 0:
            grid[i][j] = path[0]
        else:
            grid[i][j] = fresh
            fresh += 1
    added = []
    for i,j in product(range(grid_side),repeat=2):
        if i:
            added.append((grid[i-1][j],grid[i][j]))
        if j:
            added.append((grid[i][j-1],grid[i][j]))
    core = []
    for index, (a,b) in enumerate(edges+added):
        corners = [(0,1),(1,0)]
        if directed and index < len(edges):
            corners = [(1,0)]
        for corner in corners:
            core.extend(pair_rows(a,b,corner,fresh))
        fresh += 1
    groups = print_groups(core,[(path,kinds,1,1)])
    return tuple(core), groups


def flatten(groups):
    return tuple(p for g in groups for p in (g.reset,*g.links))


def matrix(fit):
    return tuple(a*b for a,b in product(fit.left,fit.right))


def local_controls():
    tested = 0
    for raw in product((F(1,7),F(1),F(9,4),F(32)), repeat=4):
        for precision in (3,17):
            fitted = rank_one_fit(raw,precision)
            assert fitted.optimal_fourth <= fitted.distortion**4
            assert fitted.distortion**4 <= fitted.optimal_fourth * (1+F(1,2**precision))**12
            for x,y in zip(raw,matrix(fitted)):
                assert x/fitted.distortion <= y <= x*fitted.distortion
            gauge = (F(3,7),F(9,11),F(5,2),F(17,3))
            rescale = [i*j for i,j in product(gauge[:2],gauge[2:])]
            moved = rank_one_fit([v*g for v,g in zip(raw,rescale)],precision)
            assert moved.distortion == fitted.distortion
            assert matrix(moved) == tuple(v*g for v,g in zip(matrix(fitted),rescale))
            tested += 1
    core,groups = cycle_source(("A5","B5","A13","B13"))
    law = JunctionStripLaw(core,flatten(groups))
    checked = 0
    for link,kind in zip(law.sequence[1:],("A5","B5","A13","B13")):
        packet = link.packet
        sites = (*packet.edge,packet.left,packet.right,*packet.helpers)
        rename = {v:i+1 for i,v in enumerate(sites)}
        named = tuple(tuple((1 if v>0 else -1)*rename[abs(v)] for v in row) for row in packet.rows)
        counts = literal_counts(named,5)
        for x,y,a,c,z in product(BITS, repeat=5):
            b=x^y
            if kind.endswith("5"):
                value = b*((a==0)+(c==0)) + int(a==c==int(kind[0]=="B") and not z)
            else:
                preferred = int(kind[0]=="B")
                value = (1+b)*((a!=preferred)+(c==preferred)) + int(a==c==z==0)
            assert counts[x+2*y+4*a+8*c+16*z] == value
            checked += 1
    return tested,checked


def conditional(law,bits):
    active = iter(bits)
    result = IDENTITY
    for link in law.sequence:
        b = next(active) if link.packet.edge else 0
        result = matrix_product(result,link.matrices[b])
    return result[0]+result[3]


def small_partitions():
    words = pins_tested = strip_sums = local_tests = 0
    alphabet = ("A5","B5","A13","B13")
    for kinds in product(alphabet,repeat=3):
        core, groups = cycle_source(kinds)
        law = JunctionStripLaw(core,flatten(groups))
        assert law.distortion <= 1 << (6*len(law.clauses))
        for bits in product(BITS,repeat=3):
            estimate = law.conditional_weight(bits)
            true = conditional(law,bits)
            assert estimate/law.distortion <= true <= estimate*law.distortion
            local_tests += 1
    for kinds in (("A5","B5","B5"),("B13","A5","A13"),("A13","A13","B5")):
        core, groups = cycle_source(kinds)
        law = JunctionStripLaw(core,flatten(groups))
        bank = literal_bank(law)
        words += len(bank)*(1 << len(law.free))
        chosen = (law.sequence[0].packet.left,law.sequence[-1].packet.left)
        for pins in ({},{0:0},{1:1,3:0},{j:1 for j in range(4)}):
            native = bank_mass(law,bank,pins)
            estimate = law.partition(pins)
            assert estimate/law.distortion <= native <= estimate*law.distortion
            pins_tested += 1
            for flips in ((),chosen):
                strip,price = law.strip_partition(groups,pins,flipped=flips)
                assert strip == estimate and price == law.distortion
                for best in (False,True):
                    raw,d = law.strip_partition(groups,pins,per_link=True,
                                                optimize_embedding=best,flipped=flips)
                    assert raw/d <= native <= raw*d
                strip_sums += 3
    return local_tests,words,pins_tested,strip_sums


def local_repairs(law,group,best):
    raw = []
    for i,link in enumerate(law.sequence[1:]):
        p = link.packet
        order = (p.left,*group.path[i:i+2],p.right)
        values = [link.matrices[w>>1&1][2*(w&1)+(w>>2)] for w in range(8)]
        raw.append((order,spin_values(values,4)))
    orders = [scope for scope,_ in raw]
    if best:
        caps = ((group.links[0].left,group.path[0]),(group.links[-1].right,group.path[-1]))
        orders,_ = optimal_face_orders((*law.edges,*caps),raw)
    repaired = []
    for i,((scope,table),chosen) in enumerate(zip(raw,orders)):
        if best and 0 < i < len(raw)-1:
            positions = tuple(chosen.index(v) for v in scope)
            assert (positions[0]-positions[2])%4 == 2 and (positions[1]-positions[3])%4 == 2
        values,_,_ = repair_face(difference_values(reorder_spin_values(scope,table,chosen)),law.precision)
        values = difference_values(reorder_spin_values(chosen,spin_values(values,4),scope))
        repaired.append(tuple(tuple(values[a+2*b+4*c] for a,c in product(BITS,repeat=2)) for b in BITS))
    return repaired


def direct_cycle_mass(tables,reset):
    """All cycle words for the four-row equality core, retaining both periods."""
    state = [IDENTITY, (0,0,0,0)]
    for matrices in tables:
        updated = []
        for parity in BITS:
            no = matrix_product(state[parity],matrices[0])
            yes = matrix_product(state[parity^1],matrices[1])
            updated.append(tuple(a+COLD*b for a,b in zip(no,yes)))
        state = updated
    total = F(0)
    for parity in BITS:
        product_matrix = matrix_product(state[parity],reset)
        total += COLD**parity*(product_matrix[0]+product_matrix[3])
    # Two global orientations and a free complementary pad on each of L+1 retained edges.
    return (1 << (len(tables)+2))*total


def actual_strip_error():
    results = []
    for length in (4,24,40):
        core,groups = cycle_source(("A5",)*length)
        law = JunctionStripLaw(core,flatten(groups))
        reset = law.sequence[0].matrices[0]
        actual = [link.matrices for link in law.sequence[1:]]
        native = direct_cycle_mass(actual,reset)
        # One fixed core orientation and hidden word, with every actual pad and helper summed.
        event = (1 << (length+1))*reset[3]*prod(m[0][3] for m in actual)
        errors = []
        moment_bounds = []
        for best in (False,True):
            repaired = local_repairs(law,groups[0],best)
            fitted = direct_cycle_mass(repaired,reset)
            errors.append(binary_log_floor(fitted/native))
            proposed = (1 << (length+1))*reset[3]*prod(m[0][3] for m in repaired)
            moment_bounds.append(binary_log_floor((event/native)**2/(proposed/fitted)))
            if length == 4:
                assert fitted == law.strip_partition(groups,per_link=True,optimize_embedding=best)[0]
        estimate = law.partition()
        assert estimate/law.distortion <= native <= estimate*law.distortion
        budget = 6*len(law.clauses)
        if length == 40:
            assert min(errors) > budget and min(moment_bounds) > 110*length
        results.append((length,budget,*errors,binary_log_floor(law.distortion),min(moment_bounds)))
    return results


def opposite_promises():
    results = []
    for length,side in ((160,1),(192,2),(256,3)):
        thirteen = 15*length//16
        start = (length-thirteen)//2
        assert thirteen % 2 == 0
        for far in BITS:
            kinds = ["B5" if j%3 else "A5" for j in range(length)]
            for i in range(thirteen):
                wants_one = i >= thirteen//2 if far else i%2
                kinds[start+i] = "B13" if wants_one else "A13"
            core,groups = cycle_source(tuple(kinds),directed=True,grid_side=side)
            law = JunctionStripLaw(core,flatten(groups))
            expected = 7*length+18+8*thirteen+8*side*(side-1)
            assert len(law.clauses) == expected
            word = dict.fromkeys(law.variables,0)
            for link in law.sequence:
                word[link.packet.left] = word[link.packet.helpers[0]] = 1
            for pos, (link,kind) in enumerate(zip(law.sequence[1:],kinds)):
                if kind.endswith("13"):
                    a = int(kind[0]=="B")
                    if pos == start:
                        word[link.packet.left] = a
                    word[link.packet.right] = 1-a
            cost = sum(all(word[abs(v)]==(v<0) for v in clause) for clause in law.clauses)
            assert cost == far*(thirteen-2)
            assert law.distortion < 1 << (6*expected)
            assert not far or 16*cost > expected
            if length == 160:
                assert law.cold_decision() == (not far)
            results.append((length,side,far,expected,cost))
    return results


def closed_cycle_and_caps():
    core,groups=cycle_source(("A5","B13","A13","B5"))
    links=list(groups[0].links)
    last = links[-1]
    old,new=last.right,links[0].left
    rows=tuple(tuple((1 if v>0 else -1)*new if abs(v)==old else v for v in row) for row in last.rows)
    links[-1]=replace(last,right=new,rows=rows)
    checks=0
    pinned = 0
    for order in ((0,1,2,3),(2,0,3,1)):
        rewired = []
        for i,p in enumerate(links):
            edge = links[order[i]].edge
            rename = dict(zip(p.edge,edge))
            rows = tuple(tuple((1 if v>0 else -1)*rename.get(abs(v),abs(v)) for v in row) for row in p.rows)
            rewired.append(replace(p,edge=edge,rows=rows))
        model=JunctionStripLaw(core,rewired)
        for b in product(BITS, repeat=4):
            v=model.conditional_weight(b)
            assert v/model.distortion <= conditional(model,b) <= v*model.distortion
            checks+=1
        bank = literal_bank(model)
        for pins in ({},{0:1},{1:0,3:1}):
            value = bank_mass(model,bank,pins)
            estimate = model.partition(pins)
            assert estimate/model.distortion <= value <= estimate*model.distortion
            pinned += 1
    return checks,pinned


if __name__ == "__main__":
    print("rational fits with diagonal gauges and literal five/thirteen-row assignments",local_controls())
    print("conditional comparisons, native words with free pads, pinned masses and explicit strips",
          small_partitions())
    print("uncut private cycle configurations",closed_cycle_and_caps())
    print("length, budget, direct and optimized errors, junction price, two-track moment floors",
          actual_strip_error())
    print("mixed long paths, attached grid side, far flag, clauses, native minimum",opposite_promises())
