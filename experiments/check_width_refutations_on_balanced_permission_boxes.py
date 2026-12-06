"""Check unrestricted shared-wire examples, monotone width saturation and actual permission hosts."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, log2
from pathlib import Path
from random import Random
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory

from bounded_resolution_on_partial_permission_inputs import (
    clean_rows, propagate, restrict_rows, width_pin_circuit, width_refutation,
)
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from kleene_matching_on_partial_permissions import augmenting_matcher, possible_values
from random_scores_on_paired_permanent_prints import fixed_panel_core, matrix_target


def validate_dag(proof, root, axioms, cap):
    selected = proof.trace(root)
    base = set(clean_rows(axioms))
    for index in selected:
        step = proof.steps[index]
        if step.rule == "A":
            assert step.clause in base
        else:
            assert step.rule == "resolution" and all(i < index for i in step.parents)
            a,b = (proof.steps[i].clause for i in step.parents)
            assert step.pivot in a and -step.pivot in b
            assert step.clause == (a-{step.pivot}) | (b-{-step.pivot})
        assert len(step.clause) <= cap
    assert not proof.steps[root].clause
    return len(selected)


def pin_oracle_checks():
    rng = Random(74813)
    tested = gates = 0
    for n in (2,3,4):
        variables = tuple(range(1,n+1))
        boxes = [tuple(s*v for v,s in zip(variables,phases) if s)
                 for phases in product((-1,0,1), repeat=n)]
        universe = (1 << len(boxes))-1
        rail_inputs = [sum((lit in box) << j for j,box in enumerate(boxes))
                       for v in variables for lit in (-v,v)]
        for _ in range(10):
            rows = [[v*rng.choice((-1,1)) for v in rng.sample(variables,rng.randrange(1,n+1))]
                    for _ in range(rng.randrange(3,10))]
            for w in range(min(2,n)+1):
                circuit,output = width_pin_circuit(rows,n,w)
                assert all(t in (0,1,8,14) for t,_ in circuit.gates)
                answer = circuit.evaluate(rail_inputs,universe)[output]
                gates += len(circuit.gates)
                for j,box in enumerate(boxes):
                    proof,root = width_refutation(rows,box,w)
                    assert (root is not None) == bool(answer >> j & 1)
                    if root is not None:
                        validate_dag(proof,root,restrict_rows(rows,box),w)
                    tested += 1
    # The four-literal input clause participates at width one after pinning its first three literals false.
    rows = [(1,2,3,4),(-4,)]
    assert width_refutation(rows,(-1,-2,-3),1)[1] is not None
    assert width_refutation(rows,(-1,-2,3),1)[1] is None
    return tested,gates


def prime_definitions(circuit, output):
    rows = []
    for index,(table,parents) in enumerate(circuit.gates,1+circuit.inputs):
        ids = [p+1 for p in parents]
        if not parents:
            rows.append((index if table else -index,))
        elif table == 1 and len(ids)==1:
            a, = ids
            rows.extend(((-index,-a),(index,a)))
        elif len(ids)==2 and table in (8,14):
            a,b = ids
            if table==8:
                rows.extend(((-index,a),(-index,b),(index,-a,-b)))
            else:
                rows.extend(((index,-a),(index,-b),(-index,a,b)))
        else:
            for val in range(1 << len(ids)):
                guard = tuple(-v if val>>i&1 else v for i,v in enumerate(ids))
                rows.append((*guard,index if table>>val&1 else -index))
    return [*rows,(output+1,)]


def controlled_matcher(opposed_parities):
    c = Circuit(4)
    a,b,cc,d = range(4)
    def gate(t,*p):
        return c.gate(t,p)
    matching = gate(14,gate(8,a,d),gate(8,b,cc))
    g = gate(6,a,b)
    if opposed_parities:
        trap = gate(8,gate(6,g,a),gate(9,g,a))
    else:
        trap = gate(8,gate(8,g,a),gate(8,gate(1,g),b))
    return c,gate(14,matching,trap),g


def free_gate_values(circuit,pins):
    vals = [{int(i+1 in pins)} if i+1 in pins or -i-1 in pins else {0,1} for i in range(circuit.inputs)]
    for table,parents in circuit.gates:
        values = set()
        for p in product(*(vals[g] for g in parents)):
            values.add(table >> sum(b<<j for j,b in enumerate(p)) & 1)
        vals.append(values)
    return vals


def reuse_checks():
    reports = []
    pins = (-3,-4)
    for opposed in (False,True):
        circuit,root,g = controlled_matcher(opposed)
        assert sum(g in p for _,p in circuit.gates) == 2
        for word in product((0,1),repeat=4):
            assert circuit.evaluate(word,1)[root] == int((word[0] and word[3]) or (word[1] and word[2]))
        assert free_gate_values(circuit,pins)[root] == {0,1}
        rows = prime_definitions(circuit,root)
        reduced,trail = propagate(rows,pins)
        if not opposed:
            negated = circuit.labels[1,(g,)] + 1
            assert reduced is None and {g+1,negated} <= trail[-1]
            assert (-negated,-g-1) in rows
            reports.append((len(rows),len(trail),0))
        else:
            assert reduced is not None
            assert width_refutation(reduced,(),1)[1] is None
            proof,k = width_refutation(reduced,(),2)
            assert k is not None
            reports.append((len(rows),len(trail),validate_dag(proof,k,reduced,2)))
    # A real previously archived augmenting-path circuit, with every wire retained exactly once.
    circuit,root = augmenting_matcher(3)
    rows = prime_definitions(circuit,root)
    counts = Counter()
    for a,b in product(combinations(range(3),2),repeat=2):
        pins = tuple(-1-3*i-j for i,j in product(a,b))
        partial = [(1,0) if -1-i in pins else (1,1) for i in range(9)]
        forward = possible_values(circuit,partial,1)[root][1]
        residual,_ = propagate(rows,pins)
        counts[bool(forward),residual is None] += 1
        for p in permutations(range(3)):
            assert any(-1-3*i-j in pins for i,j in enumerate(p))
    guards = [tuple(1 + 3*i + j for i,j in product(a,b))
              for a,b in product(combinations(range(3),2), repeat=2)]
    positives = 0
    for mask in range(1 << 9):
        word = [(mask >> i) & 1 for i in range(9)]
        match = any(all(word[3*i+j] for i,j in enumerate(p)) for p in permutations(range(3)))
        assert bool(circuit.evaluate(word,1)[root]) == match
        if match:
            assert all(any(word[lit-1] for lit in guard) for guard in guards)
            positives += 1
    detections = Counter()
    for guard in guards:
        for missing in guards:
            pin_set = tuple(-lit for lit in missing)
            detected = propagate([*rows,guard],pin_set)[0] is None
            detections[guard == missing, detected] += 1
    assert dict(detections) == {(True,True):9, (False,False):72}
    assert dict(counts) == {(True,False):9}
    return reports, len(circuit.gates),len(rows),dict(counts),positives,dict(detections)


def complete_hall_core(r):
    holes = r-1
    name = lambda i,j: 1+i*holes+j
    return [tuple(name(i,j) for j in range(holes)) for i in range(r)] + [
        (-name(i,j),-name(h,j)) for j in range(holes) for i,h in combinations(range(r),2)]


def small_hall_widths():
    results = []
    for r in (3,4):
        rows = complete_hall_core(r)
        assert propagate(rows)[0] is not None
        proof,k = width_refutation(rows,(),r-2)
        assert k is None
        unreachable = len(proof.steps)
        proof,k = width_refutation(rows,(),r-1)
        assert k is not None
        results.append((r,r-1,unreachable,validate_dag(proof,k,rows,r-1)))
    return results


def hall_information():
    # Each maximal balanced hole contains exactly one valid maximal Hall rectangle.
    verified = 0
    for r in (2,3,4):
        ell = 2*r-1
        groups = list(combinations(range(ell),r))
        holes = [(set(a),set(b)) for a,b in product(groups,repeat=2)]
        for rows,cols in holes:
            candidates = [(a,b) for a,b in holes if a <= rows and b <= cols]
            assert candidates == [(rows,cols)]
        verified += len(holes)
    # Real finite channel on the nine negative boxes: advice is a two-rectangle list.
    universe = range(9)
    lists = list(combinations(universe,2))
    dkl = lambda p,q:p*log2(p/q)+(1-p)*log2((1-p)/(1-q))
    pairs = 0
    for p in (F(2,9),F(1,2),F(4,5)):
        joint = {(x,l): (p/F(comb(8,1)) if x in l else (1-p)/comb(8,2))/9
                 for x in universe for l in lists}
        assert sum(joint.values()) == 1
        assert sum(w for (x,l),w in joint.items() if x in l) == p
        assert all(sum(joint[x,l] for x in universe)==F(1,len(lists)) for l in lists)
        information = sum(float(w)*log2(float(w*9*len(lists))) for w in joint.values())
        assert abs(information-dkl(float(p),2/9)) < 1e-12
        pairs += len(joint)
    return verified,pairs


def z3_check(rows,variables,wanted):
    solver = which("z3")
    if solver is None:
        raise RuntimeError("literal permission verification requires the z3 executable")
    with TemporaryDirectory() as directory:
        file = Path(directory)/"permissions.cnf"
        with file.open("w") as stream:
            stream.write(f"p cnf {variables} {len(rows)}\n")
            stream.writelines(" ".join(map(str,c))+" 0\n" for c in rows)
        lines = run([solver,"-dimacs",str(file)],capture_output=True,text=True,check=True).stdout.splitlines()
    assert lines[0] == ("s SATISFIABLE" if wanted else "s UNSATISFIABLE")
    if wanted:
        bits = {int(v) for l in lines[1:] if l.startswith("v ") for v in l[2:].split() if int(v)}
        assert len(bits)==variables and all(any(v in bits for v in c) for c in rows)


def physical_boxes():
    # Permission one means the physical representative is permitted, zero pins it false.
    side = 3
    core,sites,reps = fixed_panel_core(side)
    cases = clauses = 0
    for a,b in product(combinations(range(side),2), repeat=2):
        graph = [int(i not in a or j not in b) for i,j in product(range(side),repeat=2)]
        repaired = graph.copy()
        repaired[a[0]*side+b[0]] = 1
        for values,wanted in ((graph,False),(repaired,True)):
            target = matrix_target([values[i:i+side] for i in range(0,9,3)],sites,reps)
            rows = [*core,*[(-i,) for i,(_,on) in enumerate(target,1) if not on]]
            z3_check(rows,sites,wanted)
            clauses += len(rows)
            cases += 1
    # A named local negative proof: each clique needs a within-class edge of the colouring.
    host = PermissionHost(6,3)
    basics = list(combinations(range(6),2))
    assert list(host.network.edges)==[(a+1,b+1) for a,b in basics]
    clique_rows = cases_clique = 0
    for part in ((0,1,2),(0,1,3),(0,2,5)):
        colours = [int(v in part) for v in range(6)]
        graph = [int(colours[a]!=colours[b]) for a,b in basics]
        repaired = graph.copy()
        repaired[basics.index((part[0],part[1]))] = 1
        for values,wanted in ((graph,False),(repaired,True)):
            rows = [*host.clauses,*host.printed_permissions(values)]
            z3_check(rows,len(host.fields)+3*len(basics),wanted)
            clique_rows += len(rows)
            cases_clique += 1
    return (cases,clauses),(cases_clique,clique_rows)


if __name__ == "__main__":
    print("Exact pin decisions and emitted AND/OR gates",pin_oracle_checks(),flush=True)
    print("Shared wire cases and three-by-three matcher",reuse_checks(),flush=True)
    print("Exact Hall core widths and checked proof lines",small_hall_widths(),flush=True)
    print("Maximal Hall labels and joint advice probabilities",hall_information(),flush=True)
    print("Original paired and three-way permission checks",physical_boxes(),flush=True)
