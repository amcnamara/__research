"""Replay fixed, original-variable additions on DIMACS inputs and optionally run stock checkers."""

import argparse
from hashlib import sha256
from itertools import combinations
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from bounded_resolution_on_partial_permission_inputs import propagate
from fixed_rup_proofs_on_numbered_triangle_free_residuals import make_fixed_rup, write_dimacs
from one_resolution_dag_for_matching_shore_clique_permissions import MatchingShore
from width_three_consequences_of_numbered_clique_panels import public_host


def parse_dimacs(path):
    with path.open() as src:
        tag, form, variables, count = src.readline().split()
        assert (tag, form) == ("p", "cnf")
        rows = [None]
        for line in src:
            *row, end = map(int, line.split())
            assert end == 0 and all(0 < abs(x) <= int(variables) for x in row)
            rows.append(tuple(row))
    assert len(rows) == int(count)+1
    return int(variables), rows


def read_additions(drat, lrat, original, variables, width=3):
    answer = []
    for number, (rup, hinted) in enumerate(zip(drat.splitlines(), lrat.splitlines(), strict=True), original+1):
        data = tuple(map(int, hinted.split()))
        i = data.index(0)
        row, hints = data[1:i], data[i+1:-1]
        assert data[0] == number and data[-1] == 0
        assert tuple(map(int, rup.split())) == (*row, 0)
        assert len(row) <= width and all(0 < abs(x) <= variables for x in row)
        assert len(set(map(abs, row))) == len(row)
        assert hints and all(0 < h < number for h in hints)
        answer.append((row, hints))
    assert answer[-1][0] == ()
    return answer


def at_trail(row, hints, database):
    """Return the first conflict position and the number of repeated true singleton hints."""
    false = set(row)
    repeated = 0
    for j, identifier in enumerate(hints):
        rest = [x for x in database[identifier] if x not in false]
        if not rest:
            return j, repeated
        if len(rest) != 1:
            break
        literal, = rest
        repeated += -literal in false
        false.add(-literal)
    return None, repeated


def replay(database, additions, obstruction_lines):
    checked = 0
    signed_inspections = []
    for j, (row, hints) in enumerate(additions):
        stop, repeated = at_trail(row, hints, database)
        if stop is None:
            return False, j, signed_inspections
        if j in obstruction_lines:
            width = len(obstruction_lines[j])
            pos = stop-(len(hints)-width)+1
            assert 1 <= pos <= width and repeated == pos-1
            signed_inspections.append(pos)
        database.append(row)
        checked += 1
    return True, checked, signed_inspections


def stock(program, cnf, proof, extra=()):
    run = subprocess.run([program, cnf, proof, *extra], capture_output=True, text=True)
    lines = (run.stdout+run.stderr).splitlines()
    verified = any(line in ("s VERIFIED", "c VERIFIED") for line in lines)
    rejected = any(line in ("s NOT VERIFIED", "c NOT VERIFIED") for line in lines)
    if verified == rejected:
        raise RuntimeError((run.returncode, lines[-12:]))
    return verified, lines


def compare_hint_rules(directory, checkers):
    toy = directory/"hint.cnf"
    toy.write_text("p cnf 2 3\n1 0\n1 2 0\n-1 0\n")
    _, database = parse_dimacs(toy)
    for hints, valid in (((1, 1, 3, 2), True), ((1, 2, 3), False)):
        assert (at_trail((), hints, database)[0] is not None) == valid
        if checkers:
            proof = directory/"hint.lrat"
            proof.write_text("4 0 "+" ".join(map(str, hints))+" 0\n")
            status, log = stock(checkers/"lrat-check", toy, proof)
            assert status == valid
            message = "hint already satisfied" if valid else "multiple literals unassigned"
            assert any(message in line for line in log)


def local_conflict_and_census():
    n = 6
    host = public_host(n)
    edges = tuple(combinations(range(n), 2))
    counts = [0]*8
    for tri in combinations(range(n), 3):
        indices = [edges.index(e) for e in combinations(tri, 2)]
        for pattern in range(8):
            signs = [0]*len(edges)
            for i,e in enumerate(indices):
                signs[e] = (pattern >> i) & 1
            suffix = list(host.printed_permissions(signs))
            switched = [suffix[8*e+7] for e in indices]
            pins = {host.permissions[e] for e in indices}
            for e in indices:
                a = len(host.fields)+1+3*e
                pins.update((-a, -a-1))
            rest, _ = propagate(switched, pins)
            assert (rest is None) == (pattern != 7)
            counts[pattern] += 1
    masks = [sum(1 << edges.index(e) for e in combinations(t,2)) for t in combinations(range(n),3)]
    no = {g for g in range(1 << len(edges)) if all((g & m) != m for m in masks)}
    maximal = {g for g in no if all(g & (1 << j) or (g | (1 << j)) not in no for j in range(len(edges)))}
    assert len(no) == 5789 and len(maximal) == 211 and {956,5044} <= maximal and 5052 not in no
    print("six-site graph census, negative, maximal, local signed checks", 1 << len(edges),len(no),len(maximal),sum(counts))


def masks(n):
    layout = MatchingShore(n, 1 if n == 6 else 2)
    def states(word):
        bits = list(layout.fixed)
        for (i,j,_), state in zip(layout.incidences, word, strict=True):
            bits[i],bits[j] = state & 1, state >> 1
        return tuple(bits)

    if n == 6:
        for name, mask, accepted in (("max-956",956,True), ("max-5044",5044,True), ("union-5052",5052,False)):
            yield name, tuple(mask >> j & 1 for j in range(len(layout.edges))), accepted
        yield "complementary", layout.graph(5), True
        yield "two-empty", states((1,0,0,2)), True
        yield "repaired-empty-control", states((3,0,0,2)), False
    else:
        word = tuple(i%3 for i in range(len(layout.incidences)))
        yield "partial-with-core", states(word), True
        yield "repaired-with-core", states((3,*word[1:])), False


def verify_positive(word_rows, host, graph, n):
    edges = tuple(combinations(range(n), 2))
    clique = next(t for t in combinations(range(n),n//2) if all(graph[edges.index(e)] for e in combinations(t,2)))
    word = host.lift({v+1 for v in clique})
    word.extend(bytes(3*len(edges)))
    assert all(any(bool(word[abs(x)]) == (x > 0) for x in row) for row in word_rows[1:])
    return clique


def run_order(n, dest, checkers):
    proof = make_fixed_rup(n)
    drat, lrat = dest/f"n{n}.drat", dest/f"n{n}.lrat"
    drat.write_bytes(proof.drat())
    lrat.write_bytes(proof.lrat())
    additions = read_additions(drat.read_bytes(), lrat.read_bytes(), proof.original_count, proof.variables)
    triangles = dict(proof.triangles)
    assert all(additions[j][1][-3:] == addresses for j,addresses in triangles.items())
    print("order, variables, original clauses, fixed additions/hints", n,proof.variables,proof.original_count,
          len(additions),sum(len(hints) for _,hints in additions), flush=True)
    for path in (drat, lrat):
        print(path.name, path.stat().st_size, sha256(path.read_bytes()).hexdigest(), flush=True)
    for name, graph, expected in masks(n):
        host = public_host(n)
        cnf = dest/f"n{n}-{name}.cnf"
        write_dimacs(cnf,host,graph)
        var, database = parse_dimacs(cnf)
        assert var == proof.variables and len(database) == proof.original_count+1
        clique = None if expected else verify_positive(database,host,graph,n)
        accepted, position, searches = replay(database, additions, triangles)
        assert accepted == expected and (accepted or position in triangles)
        if expected:
            assert len(searches) == len(triangles)
        if checkers:
            for binary, path, flags in (("drat-trim", drat, ("-f","-U","-I")), ("lrat-check", lrat, ())):
                status, log = stock(checkers/binary,cnf,path,flags)
                assert status == expected, (binary,name,log[-15:])
                if binary == "drat-trim" and expected:
                    assert any("0 RAT lemmas" in line for line in log)
        print(name,"accepted",accepted,"complete lines",position,"signed inspections",sum(searches),
              "positive clique",clique, flush=True)
        cnf.unlink()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--checker-dir", type=Path, default=os.getenv("PNP_RUP_CHECKER"),
                        help="directory containing the compiled drat-trim and lrat-check programs")
    args = parser.parse_args()
    local_conflict_and_census()
    with TemporaryDirectory() as folder:
        root = Path(folder)
        compare_hint_rules(root, args.checker_dir)
        for order in (6, 8):
            run_order(order, root, args.checker_dir)
    print("external checkers", args.checker_dir or "not requested")
