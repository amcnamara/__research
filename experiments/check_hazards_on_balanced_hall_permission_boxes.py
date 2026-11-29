"""Compare literal completions, a deterministic matching program, and balanced Hall orbits."""

import shutil
import subprocess
import tempfile
from itertools import combinations, permutations, product
from math import comb

from check_active_cut_certificates_on_clique_inputs import packed_inputs
from kleene_matching_on_partial_permissions import augmenting_matcher, balanced_hall_boards, possible_values
from random_scores_on_paired_permanent_prints import fixed_panel_core, matrix_target


def matches(n):
    return [sum(1 << (n*i+j) for i,j in enumerate(p)) for p in permutations(range(n))]


def pack_boxes(boxes):
    # Byte packing avoids quadratic accumulation of giant bit integers.
    n = len(boxes)
    columns = []
    for values in zip(*boxes):
        z = bytearray((n+7)//8)
        o = bytearray(len(z))
        for j,value in enumerate(values):
            slot, bit = divmod(j, 8)
            if value != 1:
                z[slot] |= 1 << bit
            if value != 0:
                o[slot] |= 1 << bit
        columns.append((int.from_bytes(z,'little'), int.from_bytes(o,'little')))
    return columns, (1 << n)-1


def program_checks():
    stats = []
    for side in (2,3,4):
        circuit, output = augmenting_matcher(side)
        raw, universe = packed_inputs(side*side)
        values = circuit.evaluate(raw,universe)
        perms = matches(side)
        for x in range(1 << (side*side)):
            assert (values[output] >> x & 1) == any(p & ~x == 0 for p in perms)
        if side == 4:
            stats.append((side,len(circuit.gates),1 << (side*side)))
            continue
        boxes = tuple(product(range(3),repeat=side*side))
        inputs, universe = pack_boxes(boxes)
        z,o = possible_values(circuit, inputs, universe)[output]
        # Byte views keep the per-box result lookup constant time.
        z = z.to_bytes((len(boxes)+7)//8,'little')
        o = o.to_bytes(len(z),'little')
        actuals = forced_zero = false_hazards = forced_one = true_hazards = 0
        first_zero = None
        for index,box in enumerate(boxes):
            unknown = [i for i,v in enumerate(box) if v == 2]
            base = sum(1 << i for i,v in enumerate(box) if v == 1)
            answers = set()
            for completion in range(1 << len(unknown)):
                x = base | sum(1 << i for j,i in enumerate(unknown) if completion >> j & 1)
                answers.add(any(p & ~x == 0 for p in perms))
                actuals += 1
            j,b = divmod(index,8)
            can0,can1 = z[j] >> b & 1, o[j] >> b & 1
            assert (False not in answers or can0) and (True not in answers or can1)
            if answers == {False}:
                forced_zero += 1
                false_hazards += can1
                if can1 and first_zero is None:
                    first_zero = box
            if answers == {True}:
                forced_one += 1
                true_hazards += can0
        stats.append((side,len(circuit.gates),len(boxes),actuals,forced_zero,false_hazards,
                      forced_one,true_hazards,first_zero))
    return stats


def maximal_cuts():
    checked = 0
    for r in range(2,8):
        ell = 2*r-1
        count = 0
        for s in range(1,r+1):
            for rows in combinations(range(r),s):
                for cols in combinations(range(r),r+1-s):
                    a = set(rows) | set(range(r,r+(r-s)))
                    b = set(cols) | set(range(r+(r-s),ell))
                    assert len(a) == len(b) == r
                    for i in range(ell):
                        for j in range(ell):
                            kept = i < r and j < r and (i not in rows or j not in cols)
                            kept |= (r <= i == j)
                            assert not kept or i not in a or j not in b
                            checked += 1
                    count += 1
        assert count == comb(2*r,r+1)
    return checked


def calibration_checks():
    count = resolutions = 0
    r,side = 2,8
    hole, calibration = balanced_hall_boards(r,side)
    cards = list(combinations(range(2*r-1),r))
    boards = [(hole(a,b),False) for a,b in product(cards,repeat=2)]
    boards.append((calibration(),False))
    boards.extend((calibration(p),True) for p in permutations(range(2*r-1)))
    for box, accepted in boards:
        assert tuple(box.count(v) for v in (0,1,2)) == (51,8,5)
        unknown = [j for j,b in enumerate(box) if b == 2]
        for filling in product(range(2),repeat=len(unknown)):
            bits = box[:]
            for j,b in zip(unknown,filling):
                bits[j] = b
            # The tail is always upper triangular with all its diagonal bits one.
            assert all(bits[side*i+i] and not any(bits[side*i+j] for j in range(i))
                       for i in range(2*r-1,side))
            assert any(all(bits[side*i+j] for i,j in enumerate(p))
                       for p in permutations(range(2*r-1))) == accepted
            resolutions += 1
        count += 1
    return count, resolutions, boards


def actual_print(boards):
    z3 = shutil.which("z3")
    if not z3:
        raise RuntimeError("the independent physical check requires z3 on PATH")
    side = 8
    core,sites,reps = fixed_panel_core(side)
    yes = no = scored = 0
    for box, wanted in boards[::3]:
        for upper in (False,True):
            values = [int(x != 0 if upper else x == 1) for x in box]
            matrix = [values[j:j+side] for j in range(0,side*side,side)]
            head = matrix_target(matrix,sites,reps)
            pins = [i for i,(_,allow) in enumerate(head,1) if not allow]
            with tempfile.NamedTemporaryFile(mode="w",suffix=".cnf") as output:
                output.write(f"p cnf {sites} {len(core)+len(pins)}\n")
                output.writelines(f"{a} {b} {c} 0\n" for a,b,c in core)
                output.writelines(f"-{j} 0\n" for j in pins)
                output.flush()
                ans = subprocess.run([z3,"-dimacs",output.name],check=True,
                                     capture_output=True,text=True).stdout.splitlines()
            assert ans[0] == ("s SATISFIABLE" if wanted else "s UNSATISFIABLE")
            if wanted:
                word = {abs(int(v)): int(int(v)>0) for line in ans[1:] if line.startswith("v ")
                        for v in line[2:].split() if v != "0"}
                assert len(word) == sites and all(not word[j] for j in pins)
                assert all(any(word[abs(v)] ^ (v < 0) for v in row) for row in core)
                yes += 1
                scored += len(core)
            else:
                no += 1
    return sites, len(core), yes, no, scored


if __name__ == "__main__":
    print("augmenting programs and exhaustive completions", program_checks(), flush=True)
    print("embedded maximal Hall entries", maximal_cuts(), flush=True)
    count,resolutions,boards = calibration_checks()
    print("same-histogram boxes and all resolutions", count, resolutions, flush=True)
    print("fixed physical sites, clauses, SAT/UNSAT decisions and model rows", actual_print(boards))
