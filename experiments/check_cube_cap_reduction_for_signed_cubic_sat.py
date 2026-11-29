"""Exhaust signed corner tables, compare normal forms and check irreducible polyhedra."""

from collections import Counter
from itertools import product
from math import prod
from random import Random

import networkx as nx
import z3

from average_and_pointwise_projective_support import registered_prime
from balanced_incidence_projective_packing import signed_incidence
from check_balanced_incidence_projective_packing import physical
from check_curvature_forests_for_refined_exact_one_loss import numbered_loss
from check_input_pivots_for_projective_witness_tensors import literal_test, scramble as scramble_core
from check_parsimonious_tubes_for_planar_cubic_sat import assertions, graph_of, scramble, sources
from check_planar_faces_of_projective_exact_cover import direct_covers
from cube_cap_reduction_for_signed_cubic_sat import (
    CapLoss, CapReduction, PrismCaps, boundary_words, cap_stars, local_index,
)
from curvature_forests_for_refined_exact_one_loss import PlanePhase
from parsimonious_tubes_for_planar_cubic_sat import ClauseTubes, loss, square_count
from projective_edge_bases_for_planar_packets import physical_activity_products


def signed_stars():
    rng = Random(18748)
    counts, sizes = Counter(), Counter()
    for flags in range(64):
        rows = [(-1, 2, -3)]
        for i in range(3):
            inner = [v for j, v in enumerate(rows[0]) if j != i]
            row = [v*(-1 if (flags >> (2*i+j)) & 1 else 1) for j,v in enumerate(inner)]
            row.append((4+i)*(-1 if i == 1 else 1))
            rows.append(tuple(row))
        live = dict(enumerate(rows))
        cap, = cap_stars(live)
        accepted = boundary_words(cap, live)
        sizes[len(accepted)] += 1
        folded = CapLoss(rows)
        tables = [tuple(rng.randrange(-11, 15) for _ in range(8)) for _ in rows]
        arbitrary = CapLoss(rows, tables)
        for ext in product(range(2), repeat=3):
            costs, general, actual = [], [], set()
            for inner in product(range(2), repeat=3):
                word = inner+ext
                named = dict(enumerate(word,1))
                costs.append(loss(rows,word))
                general.append(sum(t[local_index(row,named)] for row,t in zip(rows,tables)))
                if not costs[-1]:
                    actual.add(inner)
            fixed = dict(zip((4,5,6),ext))
            for model, values in ((folded,costs),(arbitrary,general)):
                best, lifted = model.extend(fixed)
                inner_word = tuple(lifted[i] for i in (1,2,3))
                assert best == min(values) == values[list(product(range(2),repeat=3)).index(inner_word)]
                counts['exhaustive min-table assignments'] += len(values)
            predicted = {tuple(int(i == j) ^ (lit < 0) for i,lit in enumerate(cap.ring))
                         for j, need in accepted.items()
                         if need == tuple(fixed[abs(lit)] ^ (lit < 0) for lit in cap.exterior)}
            assert actual == predicted and len(actual) <= 1
            counts['six-bit support assignments'] += 8
        for a,u in accepted.items():
            for b,v in accepted.items():
                assert tuple(x ^ y for x,y in zip(u,v)) == tuple((i == a) ^ (i == b) for i in range(3))
    assert sizes == {0:6, 1:36, 2:21, 3:1}
    return counts, dict(sorted(sizes.items()))


def all_words(rows):
    n = len(rows)
    xs = [z3.Bool(f'm{i}') for i in range(n)]
    solver = z3.Solver()
    solver.add(*assertions(rows,xs))
    out = []
    while True:
        answer = solver.check()
        if answer == z3.unsat:
            return out
        assert answer == z3.sat
        model = solver.model()
        bits = tuple(int(z3.is_true(model.eval(x))) for x in xs)
        assert loss(rows,bits) == 0
        out.append(bits)
        solver.add(z3.Or(*(x != bool(bit) for x,bit in zip(xs,bits))))


def canonical(red):
    if red.impossible:
        return None
    return (sorted(tuple(sorted(row)) for row in red.rows), red.readout, red.pins)


def recovery():
    rng = Random(59517)
    counts = Counter()
    for k, original in enumerate(sources()):
        for length in (1, 2, 7):
            for experiment in range(6):
                enc = ClauseTubes(original, length)
                rows = [list(r) for r in enc.rows]
                if experiment:
                    n_changes = (1, 2, 3, 7, 12)[experiment-1]
                    for index in rng.sample(range(3*len(rows)), n_changes):
                        j,i = divmod(index,3)
                        rows[j][i] *= -1
                received, _, _ = scramble(rows,rng)
                direct = all_words(received)
                reduction = CapReduction(received)
                if experiment == 0:
                    assert reduction.rounds[:length] == [len(original)]*length
                    assert len(reduction.rows) <= len(original)
                if k < 3 or length < 7:
                    for order in ('first','last'):
                        other = CapReduction(received,order)
                        assert canonical(reduction) == canonical(other)
                        counts['normal-form comparisons'] += 1
                expected = {tuple(bits) for bits in direct}
                value, witness = reduction.solve(witness=True)
                assert value == len(expected) and ((witness is not None) == bool(expected))
                if witness:
                    assert tuple(witness[j] for j in range(1,len(rows)+1)) in expected
                for prime in (5,7):
                    weights = {j:tuple(rng.randrange(prime) for _ in range(2))
                               for j in range(1,len(rows)+1)}
                    true = sum(prod(weights[j][b] for j,b in enumerate(w,1)) for w in expected) % prime
                    val, word = reduction.solve(weights,prime,True)
                    assert val == true and (word is not None) == bool(expected)
                    if word:
                        assert tuple(word[j] for j in range(1,len(rows)+1)) in expected
                    counts['signed named-weight positions'] += len(rows)
                counts['whole signed SAT counts'] += 1
    old = sources()[1]
    enc = ClauseTubes(old,32)
    reduction = CapReduction(enc.rows)
    weights = {j:(1,1) for j in range(1,len(enc.rows)+1)}
    weights[1] = (1,3)
    val,word = reduction.solve(weights,5,True)
    assert val == 0 and loss(enc.rows,tuple(word[j] for j in range(1,len(enc.rows)+1))) == 0
    counts['all-invertible vanishing physical activities'] += len(enc.rows)
    return counts


def opposing_pins():
    base = sources()[1]
    words = sorted(direct_covers(base))
    difference = words[0] ^ words[1]
    target = next(i for i in range(1, len(base)+1) if (difference >> (i-1)) & 1)
    occurrences = [j for j,row in enumerate(base) if target in row]
    signed = []
    for j,row in enumerate(base):
        changed = [v for v in row if (difference >> (v-1)) & 1]
        if j == occurrences[0]:
            negative, = [v for v in changed if v != target]
        elif j == occurrences[1]:
            negative = target
        else:
            negative = changed[0]
        signed.append(tuple(-v if v == negative else v for v in row))
    enc = ClauseTubes(signed,1)
    counts = Counter()
    for select in range(4):
        rows = list(enc.rows)
        for k,j in enumerate(occurrences[:2]):
            if select >> k & 1:
                i = next(i for i,v in enumerate(signed[j]) if abs(v) == target)
                port, a, b = rows[4*j+i]
                rows[4*j+i] = (port,-a,-b)
        red = CapReduction(rows)
        actual = all_words(rows)
        assert red.impossible == (select == 3) == (not actual)
        assert len(red.rows) == len(base)  # No single star was intrinsically empty.
        assert red.solve(witness=True)[0] == len(actual)
        counts['shared-port veto combinations'] += 1
    open_cap = {0:(1,2,3),1:(4,2,3),2:(5,1,3),3:(6,1,2)}
    assert len(cap_stars(open_cap)) == 1
    open_cap[4] = (1,7,8)
    assert not cap_stars(open_cap)
    assert not cap_stars(dict(enumerate(sources()[0])))  # The cube has one repeated exterior.
    counts['overlap and repeated-exterior rejections'] = 2
    return counts


def irreducible():
    counts = Counter()
    rng = Random(7135)
    for k, old in enumerate(sources()):
        for length in (1, 3, 11, 29):
            model = PrismCaps(old,length)
            rows, _, _ = scramble(model.rows,rng)
            m, n = len(old),len(rows)
            assert n == (3*length+10)*m and square_count(rows) == 8*m
            dual = [[] for _ in rows]
            for j,row in enumerate(rows,1):
                for v in row:
                    dual[abs(v)-1].append(j)
            assert not cap_stars(dict(enumerate(dual)))
            kernel = CapReduction(rows)
            assert not kernel.rounds
            value, word = kernel.solve(witness=True)
            assert value == len(direct_covers(old))
            if word:
                assert loss(rows,tuple(word[i] for i in range(1,n+1))) == 0
            square_faces = [f for f in kernel.kernel.plane.faces if len(f)==4]
            assert len(square_faces) == 8*m
            degree = Counter(v for f in square_faces for v in f)
            assert max(degree.values()) == 2
            face_graph, owner = nx.Graph(), {}
            for j,face in enumerate(square_faces):
                face_graph.add_node(j)
                for v,w in zip(face,face[1:]+face[:1]):
                    e = tuple(sorted((v,w)))
                    if e in owner:
                        face_graph.add_edge(owner[e],j)
                    owner[e] = j
            assert all(len(s)==8 and nx.is_isomorphic(face_graph.subgraph(s), nx.path_graph(8))
                       for s in nx.connected_components(face_graph))
            if k < 3 and length == 1:
                assert nx.node_connectivity(graph_of(rows)) == 3
            counts['irreducible four-cycle faces'] += len(square_faces)
            for trial in range(8):
                old_word = tuple(rng.randrange(2) for _ in old)
                best = model.extend(old_word)
                perturbed = tuple(x ^ (rng.randrange(9)==0) for x in best)
                assert loss(model.rows,best) == loss(old,old_word)
                assert loss(model.rows,perturbed) >= loss(old,perturbed[:m])
                counts['irreducible fitted and perturbed rows'] += 2*n
            if length == 1 and k in (0,1):
                opt, coarse = min((loss(old,w),w) for w in product(range(2),repeat=m))
                plane = PlanePhase([tuple(v-1 for v in row) for row in model.rows],simple_dual=False)
                bits = model.extend(coarse)
                assert plane.loss(bits) == opt
                counts['irreducible numbered native rows'] += numbered_loss(plane,bits)
                counts['complete two-printer and anchor words'] += 4
    return counts


def core_prints():
    counts = Counter()
    rng = Random(7654)
    for old in sources()[:3]:
        for length in (1,2):
            enc = ClauseTubes(old,length)
            raw,fields = physical(enc.rows,len(enc.rows),compact=True)
            p = registered_prime(len(fields))
            names = list(range(1,len(fields)+1))
            weights = {v:(rng.randrange(1,p),rng.randrange(1,p)) for v in names}
            received,labels,_,flips = scramble_core(raw,names,weights,rng)
            actual = {labels[j]:weights[j][::flips[j]] for j in names}
            instance = signed_incidence(received,sorted(actual))
            pairs,scale = physical_activity_products(instance.readout,actual,p)
            reducer = CapReduction(instance.rows)
            val,word = reducer.solve(pairs,p,True)
            want = 0
            for original in direct_covers(old):
                bits = enc.extend(tuple((original>>i)&1 for i in range(len(old))))
                # The independent physical printer supplies the column at each original site.
                want += prod(weights[j][int((bits[abs(c)-1] if c else 0) ^ (c<0))]
                             for j,c in enumerate(fields,1))
            assert scale*val%p == want%p
            if word:
                complete = {v:(word[c] if c else 0)^f for v,(c,f) in instance.readout.items()}
                assert literal_test(received,complete)
                counts['checked received core clauses'] += len(received)
            counts['core field coordinates'] += len(actual)
    return counts


if __name__ == '__main__':
    for check in (signed_stars,recovery,opposing_pins,irreducible,core_prints):
        print(check.__name__,check(),flush=True)
