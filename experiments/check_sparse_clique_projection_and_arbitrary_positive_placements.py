"""All positive placements on small path hosts and independent SAT on the emitted clique cube."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations

import z3

from blind_square_completions_on_components_of_four_vertices import edge_mask, missing_edges
from check_circulation_and_disjoint_paths_on_fixed_hall_hosts import physical_scores, verify
from independent_clique_edges_on_disjoint_hall_paths import SparseCliqueCoverage


def placement_bound(n):
    @cache
    def rank(raw):
        if not raw:
            return 0
        row = raw & ((1 << n)-1)
        rest = raw >> n
        result = rank(rest)
        while row:
            bit = row & -row
            row -= bit
            same_column = bit*((1 << n**2)-1)//((1 << n)-1)
            result = max(result,1+rank(rest & ~same_column))
        return result
    # Every promised bottom permission board is counted by its unique maximum matching.
    by_width = Counter()
    good_endpoints = 0
    colliding = 0
    for rows in combinations(range(n),n-1):
        for cols in permutations(range(n),n-1):
            match = edge_mask(n,zip(rows,cols,strict=True))
            arrows = tuple(permutations(range(n-1),2))
            for k in range(1+(n-1)//2):
                for arcs in combinations(arrows,k):
                    if len({u for pair in arcs for u in pair}) != 2*k:
                        colliding += 1
                        continue
                    top = match | edge_mask(n,((rows[i],cols[j]) for i,j in arcs))
                    forced = sum(1 << e for e in range(n*n) if (top >> e & 1)
                                 and rank(top ^ (1 << e)) < n-1)
                    assert forced == match
                    surviving = []
                    raw = top
                    while True:
                        if rank(raw) == n-1:
                            assert raw & match == match
                            surviving.append(raw)
                        if not raw:
                            break
                        raw = (raw-1)&top
                    assert len(surviving) == 1 << k
                    good_endpoints += len(surviving)
                    by_width[k] += 1
    assert max(by_width) == (n-1)//2
    print("Arbitrary raw top placements by free-cell count, rank-preserving subboards, rejected shared supports",
          n,sorted(by_width.items()),good_endpoints,colliding,flush=True)


class IndependentSolver:
    def __init__(self, p):
        n = p.n
        self.solver = z3.Solver()
        self.rows = [z3.Bool(f"row_{i}") for i in range(n)]
        self.cols = [z3.Bool(f"col_{j}") for j in range(n)]
        self.switch = [z3.Bool(f"switch_{h}") for h in range(len(p.blocks))]
        self.bits = [z3.Bool(f"edge_{e}") for e in range(len(p.input_cells))]
        self.solver.add(self.rows[-1],self.cols[-1])
        orientation = {}
        for toggle,(rs,cs) in zip(self.switch,p.blocks,strict=True):
            for a,i in enumerate(rs):
                self.solver.add(self.rows[i] != z3.If(toggle,self.cols[cs[1-a]],self.cols[cs[a]]))
                orientation[i,cs[a]] = z3.Not(toggle)
                orientation[i,cs[1-a]] = toggle
        all_old = (1 << len(p.input_cells))-1
        for i,j in missing_edges(n,p.permissions(all_old)):
            self.solver.add(z3.Or(z3.Not(self.rows[i]),z3.Not(self.cols[j])))
        for (i,j),bit in zip(p.input_cells,self.bits,strict=True):
            self.solver.add(z3.Or(bit,z3.Not(self.rows[i]),z3.Not(self.cols[j])))
        self.old = [orientation[cell] for cell in p.read_cells]
        # One miter checks every returned choice on every possible source input.
        invalid = [s != self.rows[r] for s,(r,_) in zip(self.old,p.read_cells,strict=True)]
        invalid.append(z3.Not(z3.PbEq([(s,1) for s in self.old],p.target)))
        invalid.extend(z3.And(self.old[i],self.old[j],z3.Not(z))
                       for (i,j),z in zip(combinations(range(p.w),2),self.bits,strict=True))
        assert self.solver.check(z3.Or(*invalid)) == z3.unsat

    def solve(self, p, graph):
        assumptions = [v if graph>>i & 1 else z3.Not(v) for i,v in enumerate(self.bits)]
        status = self.solver.check(*assumptions)
        if status == z3.unsat:
            return None
        assert status == z3.sat
        model = self.solver.model()
        def val(v):
            return int(z3.is_true(model.eval(v,model_completion=True)))
        g = edge_mask(p.n,((r,cs[a^val(z)]) for (rs,cs),z in zip(p.blocks,self.switch,strict=True)
                           for a,r in enumerate(rs)))
        w = sum(val(v) << i for i,v in enumerate(self.rows+self.cols))
        verify(p.n,p.permissions(graph),g,w,p.blocks)
        assert p.read_guess(g) == p.read_word(w)
        return g,w


def graph_cube(w,k,exhaustive=True):
    p = SparseCliqueCoverage(w,k)
    n = p.n
    cells = tuple(combinations(range(w),2))
    b = len(cells)
    full = (1 << b)-1
    zero = p.permissions(0)
    pairs = list(missing_edges(n,zero))
    raw_diagonal = set(missing_edges(n,((1 << n**2)-1)^p.diagonal))
    common = dict(raw_diagonal)
    reverse = {j:i for i,j in common.items()}
    all_touched = []
    host = {(i,j) for rs,cs in p.blocks for i in rs for j in cs}
    for i,j in pairs:
        assert (i,j) not in host
        if (i,j) not in raw_diagonal:
            assert i in common and j in reverse
            all_touched.extend((i,reverse[j]))
    assert len(common) == n-1 and len(set(all_touched)) == len(all_touched)
    assert len(p.input_cells) == len(set(p.input_cells)) == b
    flags = [edge_mask(n,[cell]) for cell in p.input_cells]
    labels = {i:x for i,x in enumerate(p.permission_projection()) if isinstance(x,int)}
    assert labels == {n*i+j:e for e,(i,j) in enumerate(p.input_cells,1)}
    assert p.permissions(full) == zero | sum(flags)
    for e,flag in enumerate(flags):
        assert p.permissions(1 << e) == zero | flag
    assert 2*b+1 <= n <= 2*b+325*w+11
    ref = IndependentSolver(p)
    witnesses = []
    for ss in combinations(range(w),k):
        s = sum(1 << i for i in ss)
        req = sum(1 << e for e,(i,j) in enumerate(cells) if i in ss and j in ss)
        g,word = p.lift(s)
        verify(n,p.permissions(req),g,word,p.blocks)
        assert p.read_guess(g) == p.read_word(word) == s
        witnesses.append(req)
    graphs = range(full+1) if exhaustive else sorted({0,full,*witnesses})
    counts = Counter()
    for graph in graphs:
        expected_y = zero | sum(f for e,f in enumerate(flags) if graph >> e & 1)
        assert p.permissions(graph) == expected_y
        ok = any(req & graph == req for req in witnesses)
        assert (ref.solve(p,graph) is not None) == ok
        counts[ok] += 1
    print("Old vertices and target, independent positive bits, shore, fixed P4s, graph decisions",
          w,k,b,n,p.fixed.bit_count()-(n-1),sorted(counts.items()),flush=True)
    if w == 3 and k == 2:
        g,actual = ref.solve(p,1)
        assert p.read_guess(g) == 3
        good,bad = p.permissions(1),p.permissions(0)
        assert (good^bad).bit_count() == 1
        states = [good,bad,good&~g,bad&~g]
        for vertices in (2*n+1,2*n+2):
            assert physical_scores(n,states,actual,vertices) == [0,1,0,1]


if __name__ == "__main__":
    for n in (3,4,5):
        placement_bound(n)
    for w in (2,3,4):
        for k in range(2,w+1):
            graph_cube(w,k)
    graph_cube(5,3)
    graph_cube(6,3,False)
    for w in (8,16,32,64):
        p = SparseCliqueCoverage(w)
        b = w*(w-1)//2
        assert p.n <= 2*b+325*w+11
        print("Growing layout, essential pairs, actual shore, excess above 2B",w,b,p.n,p.n-2*b,flush=True)
