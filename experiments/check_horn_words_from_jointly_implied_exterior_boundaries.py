"""Check joined Horn words, measured collision paths and the native signed rows."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random

import networkx as nx

from check_local_word_lists_at_balanced_pivots import forbidden_corner, signed_path
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from horn_words_from_jointly_implied_exterior_boundaries import (
    collision_profile, consequence_triples, joint_boundary_word, native_joint_boundary_word, prime_orientation,
)
from small_components_of_the_balanced_exterior import ExteriorComponents


def extend_matching(graph, left, right, girth):
    """Preserve girth while adding a whole matching between two classes of row positions."""
    pending = list(right)
    matched = []
    repairs = 0
    for a in left:
        near_a = nx.single_source_shortest_path_length(graph, a, cutoff=girth-2)
        far = next((b for b in pending if b not in near_a), None)
        if far is not None:
            graph.add_edge(a, far)
            pending.remove(far)
            matched.append((a, far))
            continue
        b = pending.pop()
        forbidden = set(near_a) | set(nx.single_source_shortest_path_length(graph, b, cutoff=girth-2))
        old = next(((x, y) for x, y in matched if x not in forbidden and y not in forbidden), None)
        if old is None:
            raise ValueError("class is too small for this greedy girth target")
        x, y = old
        graph.remove_edge(x, y)
        graph.add_edges_from(((a, y), (x, b)))
        matched.remove(old)
        matched.extend(((a, y), (x, b)))
        repairs += 1
    return matched, repairs


def cell_layout(h, girth):
    groups = {"L":["J"]*h+["u"], "R":["K"]*h+["u"], "C":["J"]*h+["K"]*h+["T"]*h,
              "D":["T"]*h+["left", "right"]}
    graph = nx.Graph()
    positions = defaultdict(list)
    endpoints = []
    fresh = 1
    for packet, roles in groups.items():
        first = len(roles)//2
        root = fresh
        pairs = signed_path(first, root, root+1, True)
        pairs += signed_path(len(roles)-first, root, root+first, False)
        fresh += len(roles)-1
        for role, (a,b) in zip(roles, pairs):
            row = -1-len(endpoints)
            endpoints.append((a,b))
            positions[packet,role].append(row)
            graph.add_edges_from(((row,abs(a)),(row,abs(b))))
    u = 3*h+1
    named = {positions["L","u"][0]:u, positions["R","u"][0]:-u,
             positions["D","left"][0]:u+1, positions["D","right"][0]:u+2}
    graph.add_edge(positions["L","u"][0],positions["R","u"][0])
    repairs = 0
    for index, (role,a,b) in enumerate((("J","L","C"),("K","R","C"),("T","C","D"))):
        pairs, swaps = extend_matching(graph, positions[a,role], positions[b,role], girth)
        repairs += swaps
        for j, (source, target) in enumerate(sorted(pairs),1):
            name = index*h+j
            named[source] = name
            named[target] = -name if b == "D" else name
    rows = [(named[-1-i],a,b) for i,(a,b) in enumerate(endpoints)]
    return rows, graph, repairs


def chain(cells,h,girth):
    template, graph, repairs = cell_layout(h, girth)
    locals_per_cell = 3*h+1
    pivots = cells*locals_per_cell + cells+1
    rows = []
    ext_count = max(abs(v) for _,a,b in template for v in (a,b))
    for i in range(cells):
        def pivot(p):
            name = abs(p)
            if name <= locals_per_cell:
                value = i*locals_per_cell + name
            else:
                value = cells*locals_per_cell + i + name-locals_per_cell
            return value if p>0 else -value
        def exterior(v):
            value = pivots+i*ext_count+abs(v)
            return value if v>0 else -value
        rows.extend((pivot(p),exterior(a),exterior(b)) for p,a,b in template)
    return pad(rows,range(1,pivots+1),pivots+cells*ext_count+1), nx.girth(graph), repairs


def direct_resolution():
    C,D,L,R = (1,2,3,4,5), (-3,-4,-5), (1,6), (2,-6)
    truth = lambda c,b:any(b[abs(i)-1] == (i>0) for i in c)
    words = list(product((0,1),repeat=6))
    horn = lambda c,g:sum((i>0)^g[abs(i)-1] for i in c) <= 1
    assert sum(all(horn(c,g) for c in (C,D,L,R)) for g in words) == 0
    assert sum(all(horn(c,g) for c in (D,L,R)) for g in words) == 16
    assert [sum(truth(c,b) and not truth(C,b) for b in words) for c in (L,R)] == [1,1]
    assert all(not truth(L,b) or not truth(R,b) or truth(C,b) for b in words)
    groups = consequence_triples(dict(enumerate(map(frozenset,(C,D,L,R)))))
    assert len(groups)==1 and groups[0][2] == 0
    return len(words), 16


def named_chains():
    rng = Random(11173)
    results = []
    for cells, width, target in ((1,5,3),(3,7,4),(9,13,5),(1,80,8)):
        rows, girth, switches = chain(cells,width,target)
        assert girth >= target
        received, _ = transformed(rows,rng)
        model = ExteriorComponents(received)
        assert nx.is_connected(model.interaction)
        assert all(len({abs(p) for p,_,_ in block}) == len(block) for block in model.by_component.values())
        answer = joint_boundary_word(received)
        assert len(answer.groups)==cells and len(answer.primes)==4*cells
        assert prime_orientation(model.pivots, answer.primes.values()) is None
        assert answer.status=="word" and literal_score(received,answer.word)==0
        assert 30*len(model.pivots)==len(received)
        if cells<=3 and width<=7:
            incidence = nx.Graph()
            for i,row in enumerate(received,1):
                incidence.add_edges_from((-i,abs(v)) for v in row)
            core = nx.k_core(incidence,2)
            assert nx.girth(core)>=girth
            native = 0
            for decorated in (False,True):
                raw = [row for block in print_native(received,decorated)[2] for row in block]
                printed, _ = transformed(raw,rng)
                actual, word = native_joint_boundary_word(printed)
                assert actual.status=="word" and len(actual.groups)==cells
                assert literal_score(printed,word)==0
                native += len(printed)
        else:
            native = 0
        results.append((cells,width,len(received),girth,switches,native))
    return results


def growing_projection(h):
    one = (1<<h)-1
    old_allowed = joined_allowed = removed = comparisons = 0
    for data in range(1<<(3*h)):
        j, k, t = data & one, (data>>h) & one, data>>(2*h)
        old = bool(j or k or t)
        extension = any((j or u) and (k or not u) and old for u in (0,1))
        assert extension == bool(j or k)
        old_allowed += old
        joined_allowed += extension
        removed += old and not extension
        comparisons += 2
    assert old_allowed == (1<<(3*h))-1 and old_allowed-joined_allowed == removed == one
    return comparisons,removed


def embedded_cores():
    _, main = forbidden_corner(3)
    root = 7
    rows = pad(main.copy()+[(20,root,21)], [1,2,3,4,5,6,20],22)
    one = joint_boundary_word(rows)
    assert one.status=="word" and literal_score(rows,one.word)==0
    assert list(one.primes.values())==[frozenset(range(1,7))]
    pairs = signed_path(3,root,41,True) + signed_path(3,root,43,False)
    second = [(30+i,a,b) for i,(a,b) in enumerate(pairs)]
    both = pad(main.copy()+second, list(range(1,7))+list(range(30,36)),46)
    assert joint_boundary_word(both).status=="component has several minimal obstructions"
    return len(rows),len(both)


def forced_switches():
    graph = nx.Graph()
    left = list(range(1,21))
    right = list(range(101,121))
    graph.add_nodes_from(left+right)
    graph.add_edges_from(((left[-1], 200), (200, right[-1])))
    pairs, swaps = extend_matching(graph,left,right,4)
    assert swaps == 1 and len(pairs)==len(left)
    assert set(a for a,_ in pairs)==set(left) and set(b for _,b in pairs)==set(right)
    assert nx.girth(graph)>=4
    # One shorter forbidden contraction gives perfectly correlated singleton neighbors.
    short = [bits for bits in product((0,1),repeat=5) if len(set(bits[:4]))==1 and bits[4]==0]
    assert Counter((bits[0]==bits[4])+(bits[3]==bits[4]) for bits in short) == {0:1,2:1}
    return swaps,len(short)


def collision_fixture(masks, rng):
    h = 5
    count = len(masks[0])
    assert all(len(mask)==count for mask in masks)
    permits = {p:rng.randrange(2) for p in range(1,40)}
    planted = dict(permits)
    core_rows = []
    roots = []
    next_p = count+1
    for j,mask in enumerate(masks):
        root = 41+2*h*j
        roots.append(root)
        pairs = signed_path(h,root,root+1,True) + signed_path(h,root,root+h,False)
        planted.update({v:rng.randrange(2) for v in range(root, root+2*h-1)})
        repeated = {i:p for p,i in enumerate(mask,1)}
        for i,(a,b) in enumerate(pairs):
            if i in repeated:
                p = repeated[i]
            else:
                p = next_p
                next_p += 1
            p *= rng.choice((-1,1))
            a *= rng.choice((-1,1))
            b *= rng.choice((-1,1))
            if all(planted[abs(v)] == int(v<0) for v in (p,a,b)):
                a = -a
            core_rows.append((p,a,b))
    model = ExteriorComponents(pad(core_rows.copy(),range(1,next_p),100))
    groups = tuple(-r for r in roots)
    profile = collision_profile(model,(groups,))
    return model, groups, profile, planted


def boundary(rows, active_bits, repeated, first, second, gauge):
    left, right = {}, {}
    for i,(p,a,b) in enumerate(rows):
        v = abs(p)
        if i in repeated:
            left[v] = right[v] = active_bits[v]
        else:
            for spins,out in ((first,left),(second,right)):
                critical = all(spins[abs(lit)]==int(lit<0) for lit in (a,b))
                out[v] = int(p<0) ^ critical
    assert literal_score(rows,left|first)==literal_score(rows,right|second)==0
    meet = {p:gauge[p]^((u^gauge[p]) & (right[p]^gauge[p])) for p,u in left.items()}
    return left,right,meet


def good_contraction(rows, sites, repeated, gauge, frozen, planted):
    groups = defaultdict(list)
    trees = {i for i in repeated if abs(rows[i][1]) not in frozen}
    for i,(p,a,b) in enumerate(rows):
        if i not in repeated and abs(a) not in frozen and abs(b) not in frozen and gauge[abs(p)] != int(p<0):
            groups[a].append(b)
            groups[b].append(a)
    bins = defaultdict(Counter)
    best = None
    choices = 0
    free = sorted(set(sites)-frozen)
    for bits in product((0,1), repeat=len(free)):
        x = {v:planted[v] for v in frozen} | dict(zip(free,bits))
        truth = lambda v:x[abs(v)] ^ (v<0)
        if any(truth(rows[i][1]) == truth(rows[i][2]) for i in trees):
            continue
        choices += 1
        e2 = 0
        for v,others in groups.items():
            same = sum(truth(v)==truth(a) for a in others)
            bins[v,x[abs(v)]][same] += 1
            e2 += abs(2*same-len(others))
        if best is None or e2<best[0]:
            best = (e2,x)
    for (v,_),hist in bins.items():
        d = len(groups[v])
        assert all((1<<d)*hist[k] == sum(hist.values())*comb(d,k) for k in range(d+1))
    e2,x = best
    b = sum(gauge[abs(p)] != int(p<0) for p,_,_ in rows)
    assert e2*e2 <= 4*len(sites)*b
    return x,e2,len(bins),choices,len(trees)


def protected_rows():
    rng = Random(8803)
    tests = Counter()
    masks = (((0,5),(0,5)),((0,1,2),(1,3,6)),((0,1,2,3,4),(0,1,2,3,4)),
             ((0,1,2,7),(0,1,2,7)),((1,3,7),(1,3,7)), ((),()))
    for pair in masks:
        for _ in range(8):
            model, blocks, profile, planted = collision_fixture(pair,rng)
            gauge = {p:rng.randrange(2) for p in model.pivots}
            repeated_pins = {}
            ideal_witnesses = {}
            for c in blocks:
                sites = model.sites[c]
                rows = model.by_component[c]
                marked = set(profile.marked[c])
                base = {v:rng.randrange(2) for v in sites}
                pinned = set()
                for i in marked:
                    p,a,b = rows[i]
                    if planted[abs(p)] == int(p<0):
                        pinned.add(next(abs(lit) for lit in (a,b) if planted[abs(lit)] != int(lit<0)))
                first = {v:planted[v] if v in pinned else base[v] for v in sites}
                second = {v:planted[v] if v in pinned else 1-base[v] for v in sites}
                left,right,meet = boundary(rows,planted,marked,first,second,gauge)
                for p in left:
                    if p in repeated_pins:
                        assert repeated_pins[p] == (left[p],right[p],meet[p])
                    repeated_pins[p] = (left[p],right[p],meet[p])
                affected = {i for i,(_,a,b) in enumerate(rows) if abs(a) in pinned or abs(b) in pinned} | marked
                virtual = {i for i,(p,a,b) in enumerate(rows) if gauge[abs(p)] == int(p<0)
                           or (base[abs(a)]^(a<0)) != (base[abs(b)]^(b<0))}
                actual = {i for i,(p,_,_) in enumerate(rows) if meet[abs(p)]==int(p<0)}
                assert virtual-actual <= affected
                assert len(affected)<=profile.all_touched_rows
                tests["literal freeze rows"] += len(rows)
                frozen = profile.frozen_sites[c]
                x,e2,bins,choices,tree_edges = good_contraction(rows,sites,marked,gauge,frozen,planted)
                opposite = {v:b if v in frozen else 1-b for v,b in x.items()}
                _,_,word = boundary(rows,planted,marked,x,opposite,gauge)
                extra = tree_edges+sum(abs(a) in frozen or abs(b) in frozen for _,a,b in rows)
                ideal_witnesses[c] = (e2,extra,word)
                tests["conditional binomial histograms"] += bins
                tests["opposite exterior spins"] += choices
                tests["partly frozen factors"] += int(0<len(frozen)<len(sites))
                e2,extra,word = ideal_witnesses[c]
                h = {i for i,(p,_,_) in enumerate(rows) if gauge[abs(p)] == int(p<0)}
                for bits in product((0,1),repeat=len(sites)):
                    y = dict(zip(sites,bits))
                    critical = {i for i,(_,a,b) in enumerate(rows)
                                if all(y[abs(v)]==int(v<0) for v in (a,b))}
                    both_true = {i for i,(_,a,b) in enumerate(rows)
                                 if all(y[abs(v)]!=int(v<0) for v in (a,b))}
                    k = sum(word[abs(rows[i][0])] == int(rows[i][0]<0) for i in critical)
                    rhs = 3*len(critical)-(len(rows)-len(h)) + len(critical&h)+len(both_true-h)
                    assert 4*k >= rhs-e2-4*extra
                    tests["all exterior endpoint inequalities"] += 1
            assert profile.good_repeats + profile.bad_touched_rows == sum(x[1] for x in ideal_witnesses.values())
    mixed = Q(1004792327,10485760000)-40*Q(1,2**25)-Q(3,32)
    full = Q(1134553607,10485760000)-40*Q(1,2**25)-Q(3,32)
    assert mixed>Q(207,100000) and full>Q(1444,100000)
    return dict(tests),mixed,full


if __name__ == "__main__":
    print("single-premise failures and joint Horn orientations",direct_resolution(),flush=True)
    print("girth-preserving repair and sharp contraction diameter",forced_switches(),flush=True)
    print("full signed extensions of candidate C projections",growing_projection(5),flush=True)
    print("embedded single obstruction and two genuine minimal obstructions",embedded_cores(),flush=True)
    print("signed ordinary and native zero words",named_chains(),flush=True)
    print("contracted exterior laws and all protected-row inequalities",protected_rows(),flush=True)
