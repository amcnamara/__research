"""Saturate bounded-width resolution on an input face and compile its monotone pin circuit."""

from collections import defaultdict
from itertools import combinations, product

from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from interpolating_two_native_parity_computations import Proof


def clean_rows(rows):
    clauses = set()
    for row in rows:
        clause = frozenset(row)
        if 0 in clause:
            raise ValueError("zero is not a literal")
        if not any(-x in clause for x in clause):
            clauses.add(clause)
    return sorted(clauses, key=lambda c:(len(c), tuple(sorted(c))))


def restrict_rows(rows, pins):
    pins = set(pins)
    if any(-x in pins for x in pins):
        raise ValueError("the input box has contradictory pins")
    false = {-x for x in pins}
    return clean_rows(set(c)-false for c in rows if pins.isdisjoint(c))


def propagate(rows, pins=()):
    """Return the fixed point of parallel unit propagation, or its contradictory wave."""
    rows = clean_rows(rows)
    fixed = set(pins)
    trail = []
    while True:
        if any(-x in fixed for x in fixed):
            return None, trail
        residual = restrict_rows(rows,fixed)
        if frozenset() in residual:
            return None, trail
        units = {next(iter(c)) for c in residual if len(c)==1}
        if not units:
            return residual, trail
        trail.append(frozenset(units))
        fixed.update(units)


def width_refutation(rows, pins, width):
    """Find a DAG of width at most width in the syntactically restricted CNF."""
    if width < 0:
        raise ValueError("negative resolution width")
    proof = Proof((),())
    known = {}
    by_literal = defaultdict(list)
    for c in restrict_rows(rows,pins):
        if len(c) <= width:
            known[c] = proof.add(c,"A")
    empty = frozenset()
    i = 0
    while i < len(proof.steps) and empty not in known:
        clause = proof.steps[i].clause
        for pivot in sorted(clause):
            for j in by_literal[-pivot]:
                other = proof.steps[j].clause
                new = (clause-{pivot}) | (other-{-pivot})
                if len(new) > width or new in known or any(-v in new for v in new):
                    continue
                known[new] = proof.add(new,"resolution",(i,j),pivot)
                if not new:
                    return proof, known[new]
        for literal in clause:
            by_literal[literal].append(i)
        i += 1
    return proof, known.get(empty)


def width_pin_circuit(rows, variables, width):
    """A fixed, shared AND/OR circuit deciding width on all consistent signed pin sets.

    Input 2*(v-1) pins v false. The next input pins v true. Stable Boolean
    inputs therefore occupy one rail, while a free variable occupies neither.
    """
    if not 0 <= width <= variables:
        raise ValueError("width must be between zero and the number of variables")
    rows = clean_rows(rows)
    if any(abs(v)>variables for row in rows for v in row):
        raise ValueError("row literal outside the declared variables")
    catalog = [frozenset(i*s for i,s in zip(sites,signs))
               for degree in range(width+1) for sites in combinations(range(1,variables+1),degree)
               for signs in product((-1,1),repeat=degree)]
    number = {c:i for i,c in enumerate(catalog)}
    circuit = Circuit(2*variables)
    zero,one = circuit.gate(0,()),circuit.gate(1,())

    def combine(table,wires):
        identity,absorbing = (one,zero) if table==8 else (zero,one)
        unique = set(wires)
        if absorbing in unique:
            return absorbing
        unique.discard(identity)
        return circuit.fold(table,sorted(unique),int(table==8))

    def truth_rail(literal):
        return 2*(abs(literal)-1)+int(literal>0)

    # A long original clause can become a narrow axiom on the true input face.
    seeds = [[] for _ in catalog]
    for row in rows:
        for size in range(min(width,len(row))+1):
            for keep in combinations(sorted(row),size):
                clause = frozenset(keep)
                seeds[number[clause]].append(combine(8,(truth_rail(-v) for v in row-clause)))
    if width:
        for variable in range(1,variables+1):
            for literal in (-variable,variable):
                seeds[number[frozenset([literal])]].append(truth_rail(literal))
    expr = [combine(14,options) for options in seeds]

    resolvents = [[] for _ in catalog]
    by_literal = defaultdict(list)
    for i,clause in enumerate(catalog):
        for pivot in clause:
            for j in by_literal[-pivot]:
                result = (clause-{pivot}) | (catalog[j]-{-pivot})
                target = number.get(result)
                if target is not None:
                    resolvents[target].append((j,i))
        for literal in clause:
            by_literal[literal].append(i)
    # Only previously computed facts feed a new round. Fan-out is unrestricted.
    for _ in catalog:
        later = []
        for i,parents in enumerate(resolvents):
            reasons = [expr[i]]
            for left,right in parents:
                reasons.append(combine(8,(expr[left],expr[right])))
            later.append(combine(14,reasons))
        if later == expr:
            break
        expr = later
    return circuit, expr[number[frozenset()]]
