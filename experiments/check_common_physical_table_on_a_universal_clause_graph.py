"""Check signed physical features, the proper planted tags and the direct fixed-template 3-CNF program."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random

from common_physical_table_on_a_universal_clause_graph import (IncidenceCutCycles, attach_tags, block_indicator,
    canonical_scopes, feature_blocks, fixed_clause_layout, programmed_sat_layout, signed_feature, universal_program)
from crossed_control_rows_on_the_xor_path import CONTROLS, PrintedXorRing
from sat_bit_beyond_a_fixed_spacer_order import ProtectedCutOrder
from sat_bit_from_ordered_neutral_cycles import GuardedCut


def program_checks(rng):
    shapes = {}
    cells = words = 0
    for n,formulas in ((0,[[],[[]]]), (1,[[],[[1]],[[-1]],[[1],[-1]],[[1,1,-1]]]),
                       (2,[[[1,2],[-1,-2]],[[1,1,2],[-2]], [[]]]),
                       (3,[[[1,2,3]]*2, [[1,2,-2],[-1],[2]], [], [[]],
                           [tuple(i*s for i,s in zip((1,2,3),signs)) for signs in product((-1,1),repeat=3)]])):
        size = max(3,n+2)
        for formula in formulas:
            program = universal_program(n,formula)
            shape = [tuple(map(abs,row)) for row in program]
            assert shapes.setdefault(n,shape) == shape
            cells_data = []
            for start in range(0,len(program),6):
                rows = program[start:start+6]
                (ns,a,helper),(nh,b,c) = rows[:2]
                selector,first,last = -ns,helper+1,helper+2
                assert nh == -helper
                enabled = rows[2][0] > 0
                for desired in product((0,1),repeat=3):
                    def holds(lit, assignment):
                        return assignment[abs(lit)] == int(lit > 0)
                    vals = {abs(lit): bit ^ int(lit < 0) for lit,bit in zip((a,b,c),desired)}
                    minimum = 6
                    for aux in product((0,1),repeat=4):
                        vals.update(zip((selector,helper,first,last),aux))
                        loss = sum(not any(holds(z,vals) for z in row) for row in rows)
                        minimum = min(minimum,loss)
                    assert minimum == int(enabled and not any(desired))
                    cells += 1
                cells_data.append(((a,b,c),enabled))
            for raw in product((0,1),repeat=n):
                truth = lambda lit,v: v[abs(lit)-1] == int(lit>0)
                expected = all(any(truth(z,raw) for z in row) for row in formula)
                for extra in product((0,1),repeat=size-n):
                    bits = raw+extra
                    loss = sum(mark and not any(truth(z,bits) for z in row) for row,mark in cells_data)
                    assert (loss == 0) == expected
                    words += 1
    for _ in range(12):
        rows = [[rng.choice((-1,1))*rng.randrange(1,5) for _ in range(rng.randrange(4))]
                for _ in range(rng.randrange(1,6))]
        assert len(universal_program(4,rows)) == 6*8*20
    return cells,words


class SelectedNative:
    """Take two original controls per native site for exhaustive sums over all sign features."""
    def __init__(self, sites, c, a):
        self.native = PrintedXorRing(sites,a,5)
        self.c, self.sites,self.repeats = c,sites,a
        self.work = (sites*c+self.native.extra)*a
        self.equalities = self.native.equalities
        self.total = self.work+self.equalities+1

    @cache
    def row(self, original):
        if original >= self.work:
            return self.native.row(original-self.work+self.native.work)
        label,r = divmod(original,self.repeats)
        if label < self.sites*self.c:
            site,i = divmod(label,self.c)
            label = site*CONTROLS+i
        else:
            label += self.sites*(CONTROLS-self.c)
        return self.native.row(label*self.repeats+r)


def features(rng):
    src = [(1,2,3)]*8
    original = IncidenceCutCycles(GuardedCut(src,F(1,8),8),1)
    ring = SelectedNative(original.width,2,12)
    base = ProtectedCutOrder(original,ring,2,2)
    support = set()
    for j in range(len(src)):
        for k in range(3):
            blocks = list(feature_blocks(base,j,k))
            assert len(blocks) == 8*base.controls**2 and not any(b in support for b,_ in blocks)
            support.update(b for b,_ in blocks)
    changes = checked = 0
    for _ in range(20):
        signs = [[rng.randrange(2) for _ in row] for row in src]
        signed = [tuple((-1 if f else 1)*v for f,v in zip(row,(1,2,3))) for row in signs]
        code = IncidenceCutCycles(GuardedCut(signed,F(1,8),8),1)
        L = ProtectedCutOrder(code,ring,2,2)
        truth = {}
        def value(name):
            if name not in truth:
                truth[name] = rng.randrange(2)
            return truth[name]
        predicted = sum(signed_feature(base,j,k,value) for j,row in enumerate(signs) for k,t in enumerate(row) if t)
        observed = 0
        for block in range(base.blocks):
            x,y,marked = base.macro(block)
            u,v,active = L.macro(block)
            assert (u,v) == (x,y)
            if active != marked:
                assert block in support
                observed += (int(active)-int(marked))*block_indicator(base,block,value)
                changes += 1
        assert predicted == observed
        checked += int(predicted != 0)
    assert checked > 0
    return len(support),changes,checked


def universal_rows(rng):
    base = [(1,2,3)]*8
    unsat = [tuple(s*i for s,i in zip(t,(1,2,3))) for t in product((-1,1),repeat=3)]
    m0 = 32*len(base)
    h = [rng.randrange(2) for _ in range(m0)]
    rows, tag_names = attach_tags(base,h)
    alternate,_ = attach_tags(unsat,[1-b for b in h])
    assert list(map(lambda r: tuple(map(abs,r)),canonical_scopes(rows))) == [
        tuple(map(abs,r)) for r in canonical_scopes(alternate)]
    for j,z in enumerate(tag_names):
        clauses = rows[m0+4*j:m0+4*j+4]
        for bits in product((0,1),repeat=3):
            loss = sum(not any(bits[abs(i)-z] == int(i>0) for i in row) for row in clauses)
            assert loss == int(bits[0] != h[j])
    records = []
    for source in (rows,alternate):
        L,c = fixed_clause_layout(source,F(1,160),3)
        code = L.code
        n,R,u = len(source),code.replication,code.cut.bonus
        assert max(Counter(abs(x) for r in source for x in r).values()) >= m0
        assert code.width == (50*n+4*u)*R+36*n+12 <= 100*n*R
        assert c['error']*code.width <= c['signal']*R*u/32
        for term in (0,6,9,12*m0,len(code.cut.edges)-1):
            assert L.term_sign(term,L.row) == code.cut.edges[term][2]
        records.append((n,u,code.width.bit_length(),L.ring.total.bit_length()))
    assert records[0] == records[1]
    programs = [programmed_sat_layout(1,c,1)[0] for c in ([[1]],[[1],[-1]])]
    assert programs[0].ring.total == programs[1].ring.total
    assert programs[0].code.sizes == programs[1].code.sizes and programs[0].code.cut.bonus == 1
    return m0*8,records[0],(programs[0].code.cut.m,programs[0].ring.total.bit_length())


if __name__ == '__main__':
    print("local helper minima and complete programmed 3-CNF words",program_checks(Random(47486)),flush=True)
    print("disjoint sign blocks, changed native macros, nonzero exact word features",features(Random(94681)),flush=True)
    print("tag truth tables, tagged common-scaffold certificate, direct SAT shell",universal_rows(Random(552487)),flush=True)
