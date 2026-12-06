"""Check the dense raw-list construction, its Hamming weights and the literal saturation circuit."""

from collections import Counter
from itertools import combinations, permutations
from math import comb
from random import Random

import z3

from check_named_clique_witnesses_on_ordinary_edge_permissions import read
from check_shared_negations_on_matching_products import negations, pack
from hamming_weight_census_on_distinct_signed_sat_rows import (
    DistinctMobileClauses, aggregate_interval, band_counts, flip_missing_sign, incident_threshold, name_histogram,
    read_dense_word, row_weight_census, saturated_rows, saturation_circuit, saturation_word, symmetric_chains,
)
from sat_witness_inversions_on_permissions_and_binary_addresses import (
    clause_catalogue, read_fields, row_holds, write_fields,
)


def census_checks():
    extrema = 0
    for n in range(3,19):
        assert name_histogram(n) == [sum(x.bit_count() == j for x in range(1,n+1))
                                     for j in range(n.bit_length()+1)]
        weights = sorted(write_fields([row],n.bit_length()).bit_count() for row in clause_catalogue(n))
        census = row_weight_census(n)
        assert all(Counter(weights)[w] == k for w,k in enumerate(census))
        prefix = [0]
        for w in weights:
            prefix.append(prefix[-1]+w)
        for m in range(len(weights)+1):
            assert aggregate_interval(census,m) == (prefix[m],prefix[-1]-prefix[len(weights)-m])
            extrema += 2
        if n == 3:
            for m in range(9):
                lo,hi = aggregate_interval(census,m)
                assert {sum(selected) for selected in combinations(weights,m)} == set(range(lo,hi+1))
    large = []
    for p in (4,8,16,32,64,128,256):
        n = (1 << p)-1
        m = 3*comb(n,3)
        lo,hi = aggregate_interval(row_weight_census(n),m)
        large.append((p,(hi-lo).bit_length(),(3*m*(p+1)).bit_length()))
    return extrema,large


def decomposition_checks():
    names = 0
    for height in range(1,15):
        chains = symmetric_chains(height)
        assert sorted(x for chain in chains for x in chain) == list(range(1 << height))
        for chain in chains:
            assert chain[0].bit_count()+chain[-1].bit_count() == height
            assert all(a & b == a and (a ^ b).bit_count() == 1 for a,b in zip(chain,chain[1:]))
        for delta in range(1,height//4+1):
            assert sum(c[0].bit_count() <= height//2-2*delta for c in chains) == band_counts(height,delta)[0]
        names += 1 << height
    # Moving the lower token first on an eight-bit chain would immediately collide with the higher one.
    construction = DistinctMobileClauses(511,8,2,3,2)
    high,low = construction.walks[:2]
    assert high[0] == low[1] and low[-1] in high and low[-1] != high[-1]
    return names


def z3_forced_phase(n, rows, phase):
    bits = [None,*[z3.Bool(f"site_{i}") for i in range(1,n+1)]]
    solver = z3.Solver()
    solver.add(*[z3.Or(*[bits[v] if v > 0 else z3.Not(bits[-v]) for v in row]) for row in rows])
    assert solver.check() == z3.sat
    solver.add(z3.Not(bits[phase]))
    assert solver.check() == z3.unsat


def stream_checks(n,height,delta,phases,fillers,m):
    construction = DistinctMobileClauses(n,height,delta,phases,fillers,m)
    rows = construction.initial()
    catalogue = {tuple(sorted(r)) for r in rows}
    assert len(catalogue) == m
    p = n.bit_length()
    word = write_fields(rows,p)
    all_rows = len(rows)
    assert all(row_holds(row,construction.extension(None)) for row in rows)
    order = lambda rs: sorted((tuple(sorted(r,key=abs)) for r in rs),key=lambda r:tuple((abs(v),v<0) for v in r))
    sorted_rows = order(rows)
    sorted_drops = moves = z3_cases = 0
    active = []
    for slot,row,phase in construction.moves():
        old = rows[slot]
        catalogue.remove(tuple(sorted(old)))
        assert tuple(sorted(row)) not in catalogue
        catalogue.add(tuple(sorted(row)))
        rows[slot] = row
        assert old[:2] == row[:2] and old[2] & row[2] == old[2] and (old[2] ^ row[2]).bit_count() == 1
        diff = (old[2] ^ row[2]) << ((3*slot+2)*(p+1))
        assert word & diff == 0
        word |= diff
        if moves % 13 == 0:
            assert read_fields(word,m,p) == tuple(rows) and write_fields(rows,p) == word
            acquired = read_dense_word(n,rows,phases)
            assert acquired is not None and all(row_holds(r,acquired) for r in rows)
        expected = construction.extension(phase)
        assert all(row_holds(r,expected) for r in rows)
        all_rows += m
        after = order(rows)
        if any(any((abs(a) & abs(b)) != abs(a) or (a<0) > (b<0) for a,b in zip(r,t))
               for r,t in zip(sorted_rows,after)):
            sorted_drops += 1
        sorted_rows = after
        if phase is not None:
            active.append(phase)
            if len(active) <= phases:
                z3_forced_phase(n,rows,phase)
                z3_cases += 1
        moves += 1
    assert read_fields(word,m,p) == tuple(rows)
    assert active == list(construction.phases)*(len(active)//phases)
    return construction.mobile_count,moves,len(active),sorted_drops,z3_cases,all_rows


def saturation_checks(n):
    rng = Random(7441+n)
    p = n.bit_length()
    incidence = comb(n-1,2)
    samples = []
    for w in range(1 << n):
        rows = saturated_rows(n,w)
        assert len(rows) == 7*comb(n,3) and len(set(rows)) == len(rows)
        for order in range(16):
            shuffled = [tuple(rng.sample(row,3)) for row in rows]
            rng.shuffle(shuffled)
            raw = write_fields(shuffled,p)
            assert raw.bit_count() == (7*incidence*sum(i.bit_count() for i in range(1,n+1))
                                       +12*comb(n,3)-incidence*w.bit_count())
            assert saturation_word(shuffled,n) == w
            samples.append((raw,w))
    full = (1 << n)-1
    for perm in permutations(range(1,n+1)):
        w,rows = full,saturated_rows(n,full)
        for site in perm:
            old = write_fields(rows,p)
            rows = flip_missing_sign(rows,w,site)
            w ^= 1 << (site-1)
            new = write_fields(rows,p)
            assert old & new == old and (old ^ new).bit_count() == incidence
            assert saturation_word(rows,n) == w and set(rows) == set(saturated_rows(n,w))
            samples.append((new,w))
    # The named token from the doubly flipped corner ends up in different slots on the two paths.
    initial = saturated_rows(n,full)
    left = flip_missing_sign(flip_missing_sign(initial,full,1),full ^ 1,2)
    right = flip_missing_sign(flip_missing_sign(initial,full,2),full ^ 2,1)
    assert set(left) == set(right) and left != right
    circuit,outputs = saturation_circuit(n)
    assert len(negations(circuit)) == n.bit_length()
    for start in range(0,len(samples),256):
        cases = samples[start:start+256]
        values = circuit.evaluate(pack([raw for raw,w in cases],circuit.inputs),(1 << len(cases))-1)
        assert [read(values,outputs,i) for i in range(len(cases))] == [w for raw,w in cases]
    return len(samples),circuit.inputs,len(circuit.gates),len(negations(circuit))


def puncture_checks(n):
    p = n.bit_length()
    radius = min(incident_threshold(n,v)[2] for v in range(1,n+1))-1
    circuit,outputs = saturation_circuit(n,radius)
    assert len(negations(circuit)) == n.bit_length()
    cases = []
    rng = Random(5319+n)
    scored = 0
    for w in range(1 << n):
        rows = saturated_rows(n,w)
        for v in range(1,n+1):
            mode,base,sensitive = incident_threshold(n,v)
            def contributes(row):
                if mode == "upper":
                    return any(abs(lit) & v == v and (abs(lit) != v or lit < 0) for lit in row)
                return all(abs(lit) & v != abs(lit) or (abs(lit) == v and lit < 0) for lit in row)
            marked = [r for r in rows if contributes(r)]
            assert len(marked) == base+(4-(w >> (v-1) & 1))*sensitive
            if v == 1 or v == n//2:
                order = rng.sample(marked,len(marked))
                deleted = set(order[:radius])
                if len(deleted) != radius:
                    deleted.update(rng.sample([r for r in rows if r not in deleted],radius-len(deleted)))
                actual = [tuple(rng.sample(r,3)) for r in rows if r not in deleted]
                rng.shuffle(actual)
                assert all(row_holds(r,w) for r in actual)
                cases.append((write_fields(actual,p),w))
                scored += len(actual)
    values = circuit.evaluate(pack([raw for raw,w in cases],circuit.inputs),(1 << len(cases))-1)
    assert [read(values,outputs,i) for i in range(len(cases))] == [w for raw,w in cases]
    w = (1 << n)-1
    rows = saturated_rows(n,w)
    keep = rng.sample(range(len(rows)),len(rows)-radius)
    previous = write_fields([rows[j] for j in keep],p)
    for i in range(1,n+1):
        rows = flip_missing_sign(rows,w,i)
        w ^= 1 << (i-1)
        target = write_fields([rows[j] for j in keep],p)
        assert previous & target == previous and previous != target
        previous = target
    return radius,len(cases),len(circuit.gates),len(negations(circuit)),scored


if __name__ == "__main__":
    print("exact census endpoints and address bits / distinct cost cap / all-lists cap",*census_checks(),flush=True)
    print("symmetric-chain addresses, with a reversed-order collision control",decomposition_checks(),flush=True)
    for args in ((63,5,1,3,6,1024),(127,6,1,3,4,2048)):
        print("raw stream, tokens / moves / forced observations / sort drops / solver checks / clauses scored",
              args,stream_checks(*args),flush=True)
    for n in (3,4):
        print("saturated SAT, raw samples / input bits / gates / NOTs",n,saturation_checks(n),flush=True)
    for n in (4,7):
        print("punctures, deleted rows / raw cases / gates / NOTs / verified clauses",n,puncture_checks(n),flush=True)
