"""Independent ordinary SAT decisions, first-NOT restrictions and bounded-occurrence lifts."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from random import Random

import z3

from a_binary_matroid_threshold_on_literal_sat_permissions import EvaluationField, reed_solomon_program
from first_negations_on_pure_ternary_affine_sat import (
    Check, binary_rank_leaf, ordered_xor_leaf, recursive_print, solve_equations,
)
from sat_witness_inversions_on_permissions_and_binary_addresses import rank_of, row_holds


def signed_sat(host):
    bits = [None,*[z3.Bool(f"a{i}") for i in range(1,host.names+1)]]
    permission = [z3.Bool(f"allow{i}") for i in range(host.inputs)]
    solver = z3.Solver()
    for row in host.checks:
        for clause in row.clauses():
            literals = [bits[v] if v > 0 else z3.Not(bits[-v]) for v in clause]
            if row.permission is not None:
                literals.append(permission[row.permission])
            solver.add(z3.Or(*literals))
    negatives = [z3.Not(p) for p in permission]

    def decide(mask):
        return solver.check(*[neg for i,neg in enumerate(negatives) if not mask >> i & 1]) == z3.sat
    return decide


def reconstruct(original, mask):
    host = original
    checks = host.active(mask)
    word = solve_equations(host.names,checks)
    if word is not None:
        assert word >> (host.root-1) & 1
        assert all(row_holds(row,word) for row in host.required_rows(mask))
    assert all(row_holds(row,0) for row in host.required_rows(mask,pinned=False))
    return word is not None, len(checks)*4


def raw_clause(names, index):
    scope, sign = divmod(index,8)
    a = 1
    while scope >= comb(names-a,2):
        scope -= comb(names-a,2)
        a += 1
    b = a+1
    while scope >= names-b:
        scope -= names-b
        b += 1
    return tuple(v if sign >> (2-i) & 1 else -v
                 for i,v in enumerate((a,b,b+1+scope)))


def blind_decision(raw, names):
    assert len(raw) == 8*comb(names,3)
    groups = defaultdict(set)
    position = raw.find(0)
    while position >= 0:
        row = raw_clause(names,position)
        support = tuple(map(abs,row))
        groups[support].add(tuple(v<0 for v in row))
        position = raw.find(0,position+1)
    checks = []
    for support,forbidden in groups.items():
        parities = {sum(x)%2 for x in forbidden}
        assert len(forbidden) == 4 and len(parities) == 1
        checks.append(Check(support,1-parities.pop(),None))
    word = solve_equations(names, checks)
    if word is not None:
        assert all(all(row_holds(c,word) for c in row.clauses()) for row in checks)
    return word is not None


def recursive_bit(mask, level):
    if level == 0:
        return bool(mask & 3)
    half_bits = 2*((1 << level)-1)
    return recursive_bit(mask,level-1) and (
        recursive_bit(mask >> half_bits,level-1) or bool((mask >> (2*half_bits)) & 3))


def full_and_restricted():
    host = recursive_print(2,ordered_xor_leaf,1)
    decide = signed_sat(host)
    for mask in range(1 << host.inputs):
        assert decide(mask) == recursive_bit(mask,2)
    small = recursive_print(1,ordered_xor_leaf,1)
    outputs = []
    for mask in range(1 << small.inputs):
        result = blind_decision(small.permission_vector(mask),small.names)
        assert result == recursive_bit(mask,1)
        outputs.append(result)

    # Test the first gate on genuine data bits. On a mistaken probe run both
    # the monotonicity conclusion and the untouched recursive response.
    checked = missed = accepted = 0
    triples = list(combinations(range(6),3))
    monotone = [table for table in range(256)
                if all(not(table >> x & 1) or table >> (x | (1 << i)) & 1
                       for x in range(8) for i in range(3))]
    for sites,table in product(triples,monotone):
        def gate(value):
            index = sum(((value >> s) & 1) << i for i,s in enumerate(sites))
            return bool(table >> index & 1)
        for z in range(4):
            probe = 3 | (z << 4)
            if gate(probe) == bool(z):
                continue
            for y in range(4):
                lower = y | (z << 4)
                upper = 3 | (y << 2) | (z << 4)
                point = lower if z else upper
                assert gate(point) == gate(probe) and outputs[point] == bool(y)
                checked += 1
                missed += bool(z)
                accepted += not z
    assert missed and accepted
    return (1 << host.inputs, len(outputs)*8*comb(small.names,3),
            len(monotone)*len(triples), checked, missed, accepted)


def both_leaves():
    host = recursive_print(0,ordered_xor_leaf,2)
    equations = [(i,j,k,b) for i,j,k in product(range(2), repeat=3) for b in range(2)]
    failures = [sum(((((word >> i) ^ (word >> j) ^ (word >> k)) & 1) != b) << e
                    for e,(i,j,k,b) in enumerate(equations)) for word in range(4)]
    decide = signed_sat(host)
    consistent = 0
    for mask in range(1 << host.inputs):
        result = decide(mask)
        assert result == any(not(f & ~mask) for f in failures)
        consistent += result

    host = recursive_print(0,binary_rank_leaf,2,2,3)
    program,outs = reed_solomon_program(EvaluationField(2),2,3)
    forms = [program.values[v] for v in outs]
    s,d = len(forms),program.dimension
    rk = signed_sat(host)
    results = []
    for mask in range(1 << host.inputs):
        selected = [v for i,v in enumerate(forms) if not mask >> i & 1]
        targets = ((1 << d)-1) ^ (mask >> s)
        good = any(word & targets == targets and
                   all(not((v & word).bit_count()%2) for v in selected) for word in range(1 << d))
        results.append(rk(mask))
        assert results[-1] == good
    full_targets = (1 << d)-1
    for mask in range(1 << s):
        separated = any(results[mask | ((full_targets ^ (1 << i)) << s)] for i in range(d))
        assert separated == (rank_of(v for i,v in enumerate(forms) if not mask >> i & 1) < d)
    return (1 << len(equations), consistent, len(results), 1 << s)


def bounded_occurrence():
    rng = Random(23881)
    tests = rows = dense_width = 0
    largest = None
    for level,leaf,args in ((0,ordered_xor_leaf,(1,)), (1,ordered_xor_leaf,(1,)),
                            (1,binary_rank_leaf,(2,2,3)), (3,ordered_xor_leaf,(2,))):
        base = recursive_print(level,leaf,*args)
        split = base.split_occurrences()
        pairs = [pair for row in split.checks for pair in combinations(sorted(row.names),2)]
        assert len(pairs) == len(set(pairs))
        slots = Counter(v for row in split.checks for v in row.names)
        assert max(slots.values()) <= 3
        masks = [0,(1 << split.inputs)-1,*[rng.getrandbits(split.inputs) for _ in range(8)]]
        if split.inputs <= 6:
            masks = range(1 << split.inputs)
        for mask in masks:
            outcome,nrows = reconstruct(split,mask)
            assert reconstruct(base,mask)[0] == outcome
            if level == 0:
                raw = split.permission_vector(mask)
                assert blind_decision(raw,split.names) == outcome
                dense_width += len(raw)
            rows += nrows
            tests += 1
        largest = (base.names,split.names,split.inputs,len(split.checks),8*comb(split.names,3))
    return tests,rows,dense_width,largest


if __name__ == "__main__":
    print("two-level SAT, original coordinates, monotone first gates and frozen evaluations",
          full_and_restricted())
    print("ordered XOR and binary RS selector leaves", both_leaves())
    print("bounded-occurrence inputs, literal rows, dense positions and largest shape",
          bounded_occurrence())
