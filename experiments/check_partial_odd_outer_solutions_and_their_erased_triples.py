"""Literal erased-list decodes, full extensions, and a connected sharp-order family."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_sat_loss_at_five_row_junctions import print_native
from check_three_right_labels_on_two_copies_of_an_unsatisfiable_formula import (
    NONZERO, ZERO, answer_to_types, correlation, old_cells,
)
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from decoding_erased_three_and_five_label_sat_answers import decode_erased
from decoding_old_witnesses_from_short_odd_outer_lists import (
    clauses_by_component, odd_list_from_worlds, parity_set, three_worlds_from_signed_triples,
)
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, project
from public_two_copy_lists_for_gap_sat import KernelFormula, map_with_kernel


def all_small_erasures():
    clauses = [(1, 2, 3), (2, 3, 4)]
    _, worlds = three_worlds_from_signed_triples(clauses)
    rows = list(product(range(2), repeat=3))
    complete = [odd_list_from_worlds(clauses, [(w,)*3 for w in worlds], q) for q in rows]
    checked = 0
    for mask in range(256):
        answers = {q:s for i,(q,s) in enumerate(zip(rows,complete)) if mask >> i & 1}
        picked = decode_erased(clauses, 3, 3, answers)
        assert literal_score(clauses,picked)**3 <= 8-len(answers)
        checked += 1
    return checked


def actual_sparse_cubes():
    rows = [tuple(1+(i+j)%9 for j in range(3)) for i in range(9)]
    _, worlds = three_worlds_from_signed_triples(rows)
    data = {}
    for q in product(range(9), repeat=3):
        if len(set(q)) != 1:
            data[q] = odd_list_from_worlds(rows, [(w,)*3 for w in worlds], q)
    trace = []
    out = decode_erased(rows, 3, 3, data, trace)
    assert trace and literal_score(rows, out) == 0
    rng = Random(70019)
    hidden = []
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        completed = lift_named_word(rows,out,decorated)
        received,rename = transformed([r for block in blocks for r in block],rng)
        named = {abs(v):completed[u] ^ (v < 0) for u,v in rename.items()}
        assert literal_score(received,named) == 0
        hidden.append(len(received))
    # Only contexts with at most one false old clause get an answer on a true UNSAT input.
    bad_rows = contradictory_source()
    model = SharedRightCharacters(bad_rows)
    x = model.word
    local = []
    for row in bad_rows:
        scope = tuple(sorted(map(abs,row)))
        reps = model.representations[scope]
        local.append(tuple(sum(((v >> scope.index(abs(lit))) & 1) << j for j,lit in enumerate(row))
                           for v in reps))
    partial = {}
    for q in product(range(len(bad_rows)),repeat=3):
        if sum(len(local[i]) > 1 for i in q) <= 1:
            partial[q] = tuple(a|(b<<3)|(c<<6) for a,b,c in product(*(local[i] for i in q)))
    decoded = decode_erased(bad_rows,3,3,partial)
    assert 0 < literal_score(bad_rows, decoded)**3 <= len(bad_rows)**3-len(partial)
    assert all(z in (0,1) for z in x.values())
    return sum(1 for _ in data), trace, hidden, len(partial), literal_score(bad_rows,decoded)


def fifth_root():
    rng = Random(9506)
    clauses = [(1, 2, 3)] * 3
    questions = [q for q in product(range(3),repeat=5) if len(set(q)) != 1]
    for attempt in range(3000):
        columns = [rng.sample([1,2,3]+[rng.choice((1,2,3))]*2,5) for _ in range(5)]
        points = tuple(sorted(parity_set(sum(col[h] << (3*j) for j,col in enumerate(columns))
                                         for h in range(5))))
        answers = dict.fromkeys(questions,points)
        trace = []
        word = decode_erased(clauses,5,5,answers,trace)
        assert literal_score(clauses,word) == 0
        if len(trace)==2:
            break
    else:
        raise AssertionError("no two-stage cap-five test was exercised")
    # An entirely erased suffix must not defeat the choice of the densest slice.
    longer = {q+(2,):tuple(z|(1<<15) for z in labels) for q,labels in answers.items()}
    assert literal_score(clauses, decode_erased(clauses,6,5,longer))**5*3 <= 3**6-len(longer)
    return attempt+1, points, trace, len(longer)


def padded_cell(packets):
    cells = old_cells()
    encoded = KernelFormula(0, ())
    encoded.base = list(cells)
    encoded.signature = {i:i for i in range(1,46)}
    for k in range(packets):
        triple = tuple(46+3*k+i for i in range(3))
        encoded.signature.update(dict.fromkeys(triple,0))
        encoded.base.extend([(tuple(-v for v in triple),ZERO)] * 2)
    encoded.finish()
    active = [i for i,(s,_) in enumerate(encoded.types) if any(s)]
    proj = map_with_kernel(8)
    raw = {z:0 if s == 0 else (proj[1+(s-1)%15] >> ((s-1)//15)) & 1
           for v, group in encoded.occurrences.items() for s in [encoded.signature[v]] for z in group}
    q = 3*len(encoded.base)
    raw.update(dict.fromkeys(range(q+1,2*q+1),0))
    assert literal_score(encoded.rows,raw) == 1
    assert len(active) == 1029 and len(encoded.rows) == 1470+20*packets
    assert set(Counter(abs(v) for row in encoded.rows for v in row).values()) == {5}
    assert len(list(clauses_by_component(encoded.rows))) == 1
    return encoded, active


def single(t):
    return (0,) if 0 in t[1] else (1,2,3)


@cache
def binary(a,b):
    if not any(a[0]) or not any(b[0]):
        return tuple(x|(y<<3) for x,y in product(single(a),single(b)))
    return answer_to_types(a,b)


@cache
def full(types):
    total = []
    for i,j in combinations(range(3),2):
        k = 3-i-j
        for xy,z in product(binary(types[i],types[j]),single(types[k])):
            total.append(((xy&7)<<(3*i)) | ((xy>>3)<<(3*j)) | (z<<(3*k)))
    return tuple(sorted(parity_set(total)))


def pads_and_extensions():
    rng = Random(211826)
    sizes = []
    for n in (1, 27, 193):
        encoded,active = padded_cell(n)
        sizes.append((len(encoded.rows), len(active)**3))
    classes = sorted(set(encoded.types))
    passive = next(t for t in classes if not any(t[0]))
    positives = [t for t in classes if t[1]==NONZERO]
    all_cases = [t for t in product(positives, repeat=3)]
    for i in range(3):
        for a,b in product(classes,repeat=2):
            temp = [a,b]
            temp.insert(i,passive)
            all_cases.append(tuple(temp))
    all_cases.extend(tuple(rng.choice(classes) for j in range(3)) for _ in range(1800))
    histogram = Counter()
    corners = 0
    for case in all_cases:
        labels = full(case)
        histogram[len(labels)] += 1
        assert 1 <= len(labels) <= 27 and len(labels)%2 == 1
        assert all(all(((z>>(3*i))&7) in t[1] for i,t in enumerate(case)) for z in labels)
        if any(not any(t[0]) for t in case):
            assert len(labels) <= 3
        # The expected left tensor is its singleton plus each marked two-dimensional face.
        for coord in ((0,1,2),(2,0,1),(1,2,0)):
            want = {0}
            sites = [t[0][i] for t,i in zip(case,coord)]
            for i,j in combinations(range(3),2):
                if correlation(sites[i],sites[j]):
                    want ^= {0,1<<i,1<<j,(1<<i)|(1<<j)}
            assert parity_set(project(z,coord) for z in labels) == want
            corners += 1
    return sizes,len(all_cases),corners,sorted(histogram.items())


def distributed_erasures():
    # Modulo-20 choice makes the total row count a multiple of the 1029 active rows.
    total = []
    for groups in (10, 30, 50):
        packets = (1029*groups-1470)//20
        printed, active = padded_cell(packets)
        assert len(printed.rows) == 1029*groups
        active_set = set(active)
        order = active + [j for j in range(len(printed.rows)) if j not in active_set]
        assert len(set(order)) == len(order)
        for nfixed in (0, 1, 2):
            # Count on the quotient with exact equal-size fibers, including every projected margin.
            if nfixed == 0:
                erased = {(0, 0, 0)}
            elif nfixed == 1:
                erased = {(j, j, j) for j in range(groups)}
            else:
                erased = {(i, j, (i+j) % groups) for i,j in product(range(groups),repeat=2)}
            assert (0,0,0) in erased
            for positions in combinations(range(3),nfixed):
                indexed = Counter(tuple(q[i] for i in positions) for q in erased)
                assert len(indexed) == groups**nfixed and set(indexed.values()) == {1}
            total.append((groups,nfixed,len(erased)*1029**3))
    return total


def margin_bounds():
    rng = Random(8721)
    checked = 0
    for clauses in ([(1,2,3),(-1,4,5)], contradictory_source()):
        m = len(clauses)
        model = SharedRightCharacters(clauses)
        singles = []
        for row in clauses:
            s = tuple(sorted(map(abs,row)))
            singles.append(tuple(sum(((v>>s.index(abs(lit)))&1)<<j for j,lit in enumerate(row))
                                 for v in model.representations[s]))
        for rep in range(9):
            answers = {}
            missing = []
            for q in product(range(m), repeat=3):
                if sum(len(singles[r])>1 for r in q)>1 or rng.randrange(10)<=rep:
                    missing.append(q)
                else:
                    answers[q] = tuple(sum(v<<(3*j) for j,v in enumerate(x)) for x in product(*(singles[r] for r in q)))
            word = decode_erased(clauses,3,3,answers)
            lost = literal_score(clauses,word)
            for h in range(3):
                largest = max(Counter(q[:h] for q in missing).values(),default=0)
                assert lost**(3-h) <= largest
                checked += 1
    return checked


if __name__ == "__main__":
    print("Exhaustive erasure patterns on eight contextual replies",all_small_erasures())
    print("Erased diagonals, anchored recovery, hidden rows, partial UNSAT replies and recovered loss",
          actual_sparse_cubes())
    print("Five-label two-stage extraction and a wholly missing suffix",fifth_root())
    print("Connected padded sizes, erased triples and full extension comparisons",pads_and_extensions())
    print("Uniform one- and two-clause erasure margins and literal profile bounds", distributed_erasures(), margin_bounds())
