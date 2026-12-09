"""Independently check LRAT for every possible side-three choice with freely ignored fields."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_joint_matching_and_hall_witnesses import witness_menus


def obstruction():
    # Rank j is a positive wire saying the output has already incurred j decreases.
    menus = [ms or [h<<9 for h in hs] for ms,hs in witness_menus(3)]
    clauses = []
    variables = 0

    def fresh():
        nonlocal variables
        variables += 1
        return variables

    choices, ranks = [], []
    for menu in menus:
        labels = {word:fresh() for word in menu}
        choices.append(labels)
        group = list(labels.values())
        clauses.append(group)
        for i,lit in enumerate(group):
            clauses.extend([[-lit,-b] for b in group[:i]])
        bits = [fresh() for _ in range(7)]
        ranks.append(bits)
        clauses.extend([[-b,a] for a,b in zip(bits,bits[1:])])
    # Columns can be renamed once to fix the initial complete missing graph's permutation.
    clauses.append([choices[0][273]])
    for g in range(1,512):
        for e in range(9):
            if not g>>e&1:
                continue
            h = g^(1<<e)
            clauses.extend([[-a,b] for a,b in zip(ranks[h],ranks[g],strict=True)])
            if (menus[h][0]<512) != (menus[g][0]<512):
                continue
            strict = fresh()
            clauses.append([-strict,ranks[g][0]])
            clauses.extend([[-strict,-a,b] for a,b in zip(ranks[h][:-1],ranks[g][1:],strict=True)])
            clauses.append([-strict,-ranks[h][-1]])
            for w,lit in choices[h].items():
                clauses.append([-lit,strict]+([choices[g][w]] if w in choices[g] else []))
    return variables,clauses


def verify_positive_lrat(original, proof):
    # Every retained line must follow by unit propagation with its own explicit hints.
    database = dict(enumerate(map(tuple,original),1))
    additions = hints = 0
    last = None
    for line in proof:
        fields = line.split()
        if not fields or fields[1]=='d':
            continue
        index,*body = map(int,fields)
        assert index not in database and body[-1]==0
        split = body.index(0)
        clause = tuple(body[:split])
        antecedents = body[split+1:-1]
        assert antecedents and min(antecedents)>0
        true = {-lit for lit in clause}
        assert all(-lit not in true for lit in true)
        for j,ref in enumerate(antecedents,1):
            previous = database[ref]
            assert all(lit not in true for lit in previous)
            free = [lit for lit in previous if -lit not in true]
            if j==len(antecedents):
                assert not free
            else:
                assert len(free)==1
                true.add(free[0])
        database[index] = clause
        additions += 1
        hints += len(antecedents)
        last = clause
    assert last == ()
    return additions,hints


def certified_three():
    variables,clauses = obstruction()
    lean = Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical'
    solver = os.environ.get('CADICAL') or shutil.which('cadical') or str(lean)
    with tempfile.TemporaryDirectory() as work:
        formula = Path(work)/'selector.cnf'
        proof = Path(work)/'selector.lrat'
        formula.write_text(f'p cnf {variables} {len(clauses)}\n'+''.join(
            ' '.join(map(str,row))+' 0\n' for row in clauses))
        result = subprocess.run([solver,'--plain','--lrat','--no-binary',str(formula),str(proof)],
                                stdout=subprocess.DEVNULL,check=False)
        assert result.returncode==20
        with proof.open() as lines:
            checked = verify_positive_lrat(clauses,lines)
    return variables,len(clauses),*checked


if __name__=='__main__':
    print('optional two-sign obstruction: variables, clauses, checked additions and hints',certified_three())
