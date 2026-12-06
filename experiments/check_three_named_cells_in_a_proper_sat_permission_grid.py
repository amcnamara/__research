"""Full assignments, public signed-permission coordinates and the dyadic integer crossing."""

from itertools import permutations
from math import comb
from random import Random

import z3

from sat_witness_inversions_on_permissions_and_binary_addresses import clause_catalogue
from three_named_cells_in_a_proper_sat_permission_grid import ThreeCellGrid, dyadic_counts, permission_index


def signed_solver(grid):
    bits = [None,*[z3.Bool(f"v{i}") for i in range(1,grid.n+1)]]
    solver = z3.Solver()
    solver.add(*[z3.Or(*[bits[v] if v > 0 else z3.Not(bits[-v]) for v in row]) for row in grid.rows])
    return solver,bits


def read_model(solver,bits):
    model = solver.model()
    return bytes([0,*[int(z3.is_true(model.eval(v,model_completion=True))) for v in bits[1:]]])


def full_models(grid):
    solver,bits = signed_solver(grid)
    observed = set()
    while solver.check() == z3.sat:
        word = read_model(solver,bits)
        assert grid.satisfies(grid.rows,word) and word not in observed
        observed.add(word)
        solver.add(z3.Or(*[z3.Not(v) if word[i] else v for i,v in enumerate(bits[1:],1)]))
    return observed


def grid_checks(height,columns,exhaust):
    grid = ThreeCellGrid(height,columns)
    triples = list(grid.triples())
    assert len(triples) == comb(height,3)*columns**3
    assert len({tuple(sorted(row)) for row in grid.rows}) == len(grid.rows)
    expected = {bytes(grid.extend(order)) for t in triples for order in permutations(t)}
    assert len(expected) == 6*len(triples)
    assert all(grid.satisfies(grid.rows,word) for word in expected)
    if exhaust:
        assert full_models(grid) == expected
    solver,bits = signed_solver(grid)
    cells = bits[1:grid.cells+1]
    collides = [z3.And(bits[grid.cell(i,a)],bits[grid.cell(i,b)]) for i in range(height)
                for a in range(columns) for b in range(a)]
    solver.add(z3.Or(z3.Sum([z3.If(v,1,0) for v in cells]) != 3,*collides))
    assert solver.check() == z3.unsat
    return grid.n,len(grid.rows),len(triples),len(expected)


def raw_permissions():
    grid = ThreeCellGrid(3,2)
    catalogue = clause_catalogue(grid.n)
    assert all(permission_index(grid.n,row) == i and permission_index(grid.n,tuple(reversed(row))) == i
               for i,row in enumerate(catalogue))
    fixed = bytearray([1])*len(catalogue)
    for row in grid.rows:
        fixed[permission_index(grid.n,row)] = 0
    candidates = list(grid.triples())
    option_indices = [permission_index(grid.n,tuple(-v for v in t)) for t in candidates]
    models = full_models(grid)
    cases = verified = 0
    for mask in range(1 << len(candidates)):
        raw = fixed.copy()
        for j,index in enumerate(option_indices):
            raw[index] = (mask >> j) & 1
        required = [catalogue[i] for i,bit in enumerate(raw) if not bit]
        assert len(required) == len(grid.rows)+len(candidates)-mask.bit_count()
        accepted = [w for w in models if grid.satisfies(required,w)]
        assert len(accepted) == 6*mask.bit_count()
        projected = {tuple(i for i in range(1,grid.cells+1) if w[i]) for w in accepted}
        assert projected == {t for j,t in enumerate(candidates) if mask >> j & 1}
        cases += 1
        verified += len(accepted)
    # Ask the SAT solver for each full report, then turn off exactly its original negative-triple permission.
    solver,bits = signed_solver(grid)
    raw = fixed.copy()
    path = []
    while solver.check() == z3.sat:
        word = read_model(solver,bits)
        t = tuple(i for i in range(1,grid.cells+1) if word[i])
        assert t not in path and len(t) == 3
        index = permission_index(grid.n,tuple(-v for v in t))
        assert raw[index] == 1 and not grid.satisfies([catalogue[index]],word)
        raw[index] = 0
        path.append(t)
        solver.add(z3.Or(*[z3.Not(bits[i]) for i in t]))
    assert set(path) == set(candidates)
    # Removing a single reverse column check admits a fourth genuinely named old cell.
    picks = (grid.cell(0,0),grid.cell(1,0),grid.cell(2,0))
    bad = grid.extend(picks)
    extra = grid.cell(0,1)
    bad[extra] = 1
    missed = [r for r in grid.rows if not grid.satisfies([r],bad)]
    assert missed == [(-grid.row_choices[0][0][0],-extra,grid.column_choices[0][0][1])]
    return len(catalogue),cases,verified,path,missed


def large_control():
    n = 1 << 15
    side,used,menu,low,up = dyadic_counts(15)
    assert (side,used,menu,low,up) == (174,32523,4545904342176,43,43)
    grid = ThreeCellGrid(side,side,n)
    coordinates = {permission_index(n,row) for row in grid.rows}
    assert len(coordinates) == len(grid.rows) == 304218
    assert max(coordinates) < 8*comb(n,3)
    rng = Random(45061)
    first = None
    for _ in range(5):
        t = tuple(grid.cell(i,rng.randrange(side)) for i in rng.sample(range(side),3))
        ordered = list(t)
        rng.shuffle(ordered)
        word = grid.extend(ordered)
        assert grid.satisfies(grid.rows,word)
        if first is not None:
            assert grid.satisfies([first],word)
        else:
            first = tuple(-v for v in t)
            index = permission_index(n,first)
            assert index not in coordinates and not grid.satisfies([first],word)
    for j in range(15,257):
        a,used,M,low,up = dyadic_counts(j)
        n = 1 << j
        assert used <= n and M > n**3//8 and low == up == 3*j-2
    return len(grid.rows),5*len(grid.rows),8*comb(grid.n,3),dyadic_counts(14),dyadic_counts(15)


if __name__ == "__main__":
    for case in ((3,2,True),(4,3,True),(5,4,False)):
        print("grid, all names / required signed rows / projected triples / complete role assignments",
              case,grid_checks(*case),flush=True)
    print("raw coordinates / permission inputs / full successes / eliminated reports / missing ternary",
          raw_permissions(),flush=True)
    print("dyadic control, required clauses / verified clause instances / complete cube width / two thresholds",
          large_control(),flush=True)
