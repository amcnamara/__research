"""Verify clause spans, all-YES raw address cubes, and literal mobile-address chains."""

from collections import Counter
from itertools import combinations
from math import comb
from random import Random

import z3

from check_named_clique_witnesses_on_ordinary_edge_permissions import make_tapes, read
from check_shared_negations_on_matching_products import negations, pack
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from fair_coin_circuits_for_named_matching_witnesses import compile_by_rank, invert_all
from named_clique_witnesses_on_ordinary_edge_permissions import catalogue_isolator
from sat_witness_inversions_on_permissions_and_binary_addresses import (
    AddressedTripleChoices, MobileAddressRows, ModularAddressCube, as_mask, clause_catalogue, false_polynomials,
    rank_of, read_fields, row_holds, write_fields,
)


def permission_checks():
    rng = Random(51307)
    polynomial_checks = menus = 0
    finite = []
    for n in range(3,8):
        rows = clause_catalogue(n)
        terms, vectors = false_polynomials(n,rows)
        assert len(terms) == sum(comb(n,i) for i in range(4)) == rank_of(vectors)
        requirements = []
        for assignment in range(1 << n):
            evaluation = as_mask(i for i,s in enumerate(terms) if all(assignment >> (v-1) & 1 for v in s))
            falsified = as_mask(i for i,row in enumerate(rows) if not row_holds(row,assignment))
            polynomial = as_mask(i for i,poly in enumerate(vectors) if (poly & evaluation).bit_count() % 2)
            assert falsified == polynomial
            requirements.append(falsified)
            polynomial_checks += len(rows)
        full = (1 << len(rows))-1
        feasible = lambda g: [w for w,need in enumerate(requirements) if need & g == need]
        if n == 3:
            source = list(range(1 << len(rows)))
        else:
            source = [full ^ as_mask(rng.sample(range(len(rows)),rng.randrange(1,2*len(terms))))
                      for _ in range(80)]
        ranks, answers = [], []
        for g in source:
            missing = [v for i,v in enumerate(vectors) if not g >> i & 1]
            dim = rank_of(missing)
            menu = feasible(g)
            assert dim < len(terms) or not menu
            rank = max(0,len(terms)-1-dim)
            ranks.append(rank)
            answers.append((1 << n) | menu[0] if menu else 0)
            for i,x in enumerate(vectors):
                if g >> i & 1 and rank_of([*missing,x]) == dim:
                    assert feasible(g ^ (1 << i)) == menu
                    menus += 1
        if n != 3:
            continue
        a, outputs, levels, comparisons = compile_by_rank(len(rows),n+1,ranks,answers)
        values = a.evaluate(pack(source,len(rows)),(1 << len(source))-1)
        assert [read(values,outputs,j) for j in range(len(source))] == answers
        tapes = make_tapes(len(requirements),3,8)
        named = [(1 << n) | w for w in range(1 << n)]
        b, flagged = catalogue_isolator(len(rows),requirements,named,n+1,tapes)
        keys = list(range(1 << b.inputs))
        values = b.evaluate(pack(keys,b.inputs),(1 << len(keys))-1)
        successes = Counter()
        for j in keys:
            graph = j & full
            word = read(values,flagged,j)
            if word:
                assert word in named and requirements[word ^ (1 << n)] & graph == requirements[word ^ (1 << n)]
                successes[graph] += 1
        finite = [len(source),levels,comparisons,len(negations(a)),len(keys),len(negations(b)),
                  min(successes[g] for g in source if answers[g])]
    return polynomial_checks, menus, finite


def z3_projections(rows, variables, width):
    """Use only actual signed rows. Project independently found models onto the old variables."""
    bits = [None, *(z3.Bool(f"v{i}") for i in range(1,variables+1))]
    solver = z3.Solver()
    solver.add(*[z3.Or(*[bits[abs(lit)] if lit > 0 else z3.Not(bits[-lit]) for lit in row])
                 for row in rows])
    results = set()
    while solver.check() == z3.sat:
        model = solver.model()
        word = as_mask(i for i,bit in enumerate(bits[1:]) if z3.is_true(model.eval(bit,model_completion=True)))
        projected = word & ((1 << width)-1)
        assert all(row_holds(row,word) for row in rows)
        assert projected not in {small for small, big in results}
        results.add((projected,word))
        # Exclude the entire full model to check uniqueness of the ancillary assignment as well.
        solver.add(z3.Or(*[z3.Not(bits[i+1]) if word >> i & 1 else bits[i+1] for i in range(variables)]))
    return results


def boundary_reader(table):
    """Hardwired raw positions for this subcube, with a paid first-zero priority implementation."""
    slots = len(table.triples)
    row_count = len(table.fixed)+2*slots
    field_bits = table.address_bits+1
    raw = Circuit(3*row_count*field_bits)
    first_address_bit = table.offset.bit_length()-1
    # First literal of right row i carries y_i, using a one-based, unsigned ordinary address.
    control_wires = [3*(len(table.fixed)+2*i+1)*field_bits+first_address_bit for i in range(slots-1)]
    complement = invert_all(raw,control_wires)
    common = raw.gate(1, ())
    select = []
    for y, no in zip(control_wires,complement):
        select.append(raw.gate(8,(common,no)))
        common = raw.gate(8,(common,y))
    select.append(common)
    full = [table.extension(c) for c in table.choices]
    outputs = [raw.fold(14,(gate for gate,word in zip(select,full) if word >> bit & 1),0)
               for bit in range(table.variables)]
    assert len(negations(raw)) == (slots-1).bit_length()
    return raw, outputs


def triple_controls(size):
    table = AddressedTripleChoices(size)
    slots = len(table.triples)
    full = [table.extension(c) for c in table.choices]
    for w in range(1 << size):
        word = table.extension(w)
        valid = all(row_holds(row,word) for row in table.fixed)
        assert valid == (w.bit_count() == 3)
    checks = []
    independent = 0
    for boundary in (False,True):
        writer = table.boundary_rows if boundary else table.permission_rows
        width = slots-1 if boundary else slots
        records = [write_fields(writer(s),table.address_bits) for s in range(1 << width)]
        length = len(writer(0))
        observed = []
        for s,record in enumerate(records):
            physical = read_fields(record,length,table.address_bits)
            assert physical == writer(s)
            assert len({tuple(sorted(row)) for row in physical}) == length
            predicted = table.enabled(s) if boundary else s
            suffix = physical[len(table.fixed):]
            valid = as_mask(i for i,a in enumerate(full) if all(row_holds(row,a) for row in suffix))
            assert valid == predicted and (not boundary or valid)
            observed.append(valid)
            if size == 4 or s in (0,1,7,85,156,len(records)-1):
                expected = {(table.choices[i],full[i]) for i in range(slots) if valid >> i & 1}
                assert z3_projections(physical, table.variables, size) == expected
                independent += 1
        covers = 0
        for s,record in enumerate(records):
            for j in range(width):
                if not s >> j & 1:
                    other = records[s | (1 << j)]
                    assert other & record == record and (record ^ other).bit_count() == 1+boundary
                    covers += 1
        checks.append((len(records),length,covers,sum(value.bit_count() for value in observed)))
        if boundary:
            for i in range(slots):
                s = (1 << i)-1
                assert observed[s] == 1 << i
                if i+1 == slots:
                    continue
                diff = records[s] ^ records[2*s+1]
                lower_bit, upper_bit = diff & -diff, 1 << (diff.bit_length()-1)
                assert lower_bit | upper_bit == diff
                for bit, expected in ((upper_bit, {i,i+1}),(lower_bit,set())):
                    between = read_fields(records[s] | bit,length,table.address_bits)
                    actual = {j for j,w in enumerate(full) if all(row_holds(row,w) for row in between)}
                    assert actual == expected
            circuit, wires = boundary_reader(table)
            values = circuit.evaluate(pack(records,circuit.inputs),(1 << len(records))-1)
            for i,allowed in enumerate(observed):
                first = (allowed & -allowed).bit_length()-1
                assert read(values,wires,i) == full[first]
            checks.append((circuit.inputs,len(circuit.gates),len(negations(circuit)),slots))
    return table.variables, checks, independent


def mobile_checks(height,count,phases,distinct,all_names):
    source = MobileAddressRows(height,count,phases,distinct=distinct,use_all_names=all_names)
    words = [source.extension(None), *(source.extension(x) for x in source.phases)]
    sampled = []
    last = 0
    evaluations = 0
    for step in range(height*count+1):
        rows = source.rows(step)
        packed = write_fields(rows,source.address_bits)
        assert read_fields(packed,len(rows),source.address_bits) == rows
        if step:
            assert last & packed == last and (last ^ packed).bit_count() == 1
        last = packed
        if distinct:
            assert len({tuple(sorted(row)) for row in rows}) == len(rows)
        ok = [i for i,word in enumerate(words) if all(row_holds(row,word) for row in rows)]
        evaluations += len(rows)*len(words)
        position = step % height
        if position:
            phase = 1+(position-1) % phases
            assert ok == [phase]
            if position <= phases*((height-1)//phases):
                sampled.append(phase)
        else:
            assert ok == list(range(1+phases))
    assert sampled == list(range(1,phases+1))*(count*((height-1)//phases))
    T = len(sampled)
    for i in range(T):
        for j in range(i,T):
            assert max(Counter(sampled[i:j+1]).values()) <= (j-i+phases)//phases
    return source.variables,len(source.fixed)+count,height*count,T,evaluations


def modular_reader(source):
    row_bits = 3*(source.address_bits+1)
    raw = Circuit(row_bits*len(source.rows(0)))
    wires = []
    for i in range(source.slots):
        row = len(source.fixed)+i*source.modulus**2
        address = row_bits*row+source.address_bits+1
        wires.extend(address+j for j in range(source.height))
    negative = invert_all(raw,wires)
    zero = raw.gate(0, ())
    one = raw.gate(1, ())
    outputs = [zero]*source.variables
    for name in source.true_table:
        outputs[name-1] = one
    state = [one, *([zero]*(source.modulus-1))]
    for i,names in enumerate(source.states):
        for name,bit in zip(names,state):
            outputs[name-1] = bit
        for j in range(i*source.height,min((i+1)*source.height,len(wires))):
            yes, no = wires[j], negative[j]
            state = [raw.gate(14,(raw.gate(8,(keep,no)),raw.gate(8,(state[c-1],yes))))
                     for c,keep in enumerate(state)]
    return raw, outputs


def modular_checks(height,slots,phases):
    source = ModularAddressCube(height,slots,phases)
    width = height*slots
    packed = []
    compared = oracle = 0
    for data in range(1 << width):
        rows = source.rows(data)
        assert len({tuple(sorted(row)) for row in rows}) == len(rows)
        record = write_fields(rows,source.address_bits)
        printed = read_fields(record,len(rows),source.address_bits)
        assert printed == rows
        packed.append(record)
        expected = source.extension(data)
        assert all(row_holds(row,expected) for row in printed)
        if width <= 4 or data in (0,1,17,31,(1 << width)-1):
            assert z3_projections(printed,source.variables,source.variables) == {(expected,expected)}
            oracle += 1
        compared += len(rows)
    circuit, outputs = modular_reader(source)
    assert len(negations(circuit)) == width.bit_length()
    values = circuit.evaluate(pack(packed,circuit.inputs),(1 << len(packed))-1)
    covers = 0
    for data,record in enumerate(packed):
        assert read(values,outputs,data) == source.extension(data)
        for i in range(width):
            if not data >> i & 1:
                other = packed[data | (1 << i)]
                assert record & other == record and (record ^ other).bit_count() == phases**2
                covers += 1
    seen = []
    for j in range(width+1):
        word = source.extension((1 << j)-1)
        seen.append(tuple(i for i,name in enumerate(source.states[-1]) if word >> (name-1) & 1))
    assert seen == [(i % phases,) for i in range(width+1)]
    return len(packed),source.variables,len(source.rows(0)),circuit.inputs,covers,len(negations(circuit)),oracle,compared


if __name__ == "__main__":
    print("permission polynomial evaluations, invisible-edge menus, exact and fair circuits",
          permission_checks(),flush=True)
    for size in (4,5):
        print("old exact-three size, declared names, raw permission and boundary records, Z3 models checked",
              size,*triple_controls(size),flush=True)
    for case in ((6,12,2,False,False),(8,15,3,True,False),(7,20,3,True,True)):
        print("mobile address instance, names, rows, raw one-bit steps, periodic observations, row evaluations",
              case,*mobile_checks(*case),flush=True)
    for case in ((2,2,3),(3,3,4)):
        print("whole modular address cube, inputs/names/rows/raw fields/covers/NOTs/Z3/literal evaluations",
              case,*modular_checks(*case),flush=True)
