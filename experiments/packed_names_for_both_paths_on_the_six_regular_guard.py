"""Literal two-tap calibration beyond the service rows on the six-use controls.

This is a forward check with the actual prism and recovered split choices.
Bundle coordinates are predecoded. The repeated verifier clauses are implicit.
"""

from collections import Counter
from itertools import product
from types import SimpleNamespace

import networkx as nx
import numpy as np

from check_the_guarded_split_twice_at_the_numbered_prism_marker import data
from check_the_one_sixth_guarded_prism_marker import selection
from check_sat_loss_at_five_row_junctions import print_native
from gaussian_witnesses_on_signed_ordinary_triples import _private_truths
from conditioned_cyclic_planar_sat_spin_words import edge_options
from linear_positive_triples_on_a_programmable_prism import linear_marker, Split, sorted_row
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard
from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard


def one_variable(conflict):
    # Vertex IDs 0,1 are the two literal positions. Red visits both.
    red = (3,{3:(5,), 5:(0,), 0:(1,), 1:(-1,)})
    blue = (2,{2:(0,1) if conflict else (0,4), 0:(4,) if conflict else (1,),
               1:(4,), 4:(-1,)})
    return SixGuard(6,red,blue)


def actual_program(n,clauses,inverted):
    # Same two_taps as in the predecessor. Cache the common first default.
    a = linear_marker(n,clauses,0)
    rows = list(a.layers[0].rows)
    b = a.source.old.marker
    j = rows.index((a.source.complement[b],b,b+1))
    rows[0],rows[j] = rows[j],rows[0]
    first = Split(rows,inverted).program
    base = first.default
    order = tuple(sorted_row(row,base,first.marker) for part in first.parts() for row in part)
    return Split(order,inverted,by_color=True).program


def first_code(rec,guard,words):
    return [selection(rec,guard,v) for v in [None]+list(words)]


def service_word(program,sel):
    m = program.m
    digits = np.zeros((m,3,3),dtype=np.uint8)
    seen = set()
    for j in sel:
        for _ in range(3):
            a,b = divmod(j,3)
            assert a not in seen
            seen.add(a)
            for k in range(3):
                digits[a,(b+k)%3,k] = 1
            j = program.successor[j]
    assert len(seen)==m
    return digits.reshape(-1)


def calibration():
    # List all three actual minimizing words. Column indices match
    # original_ground in three_positive_uses_for_a_guarded_prism_marker.
    table = {}
    for b in (0,1):
        edge = edge_options(0,b,1-b,(0,)*12)[1][0]
        assert len(edge)==3
        a = 0 if b else 5
        table[b,-1] = edge
        for wanted in (0,1):
            table[b,wanted] = [x for x in edge if ((x>>(a+3))&1)==wanted]
        for j in range(3):
            table[b,2+j] = [x for x in edge if all(
                ((x>>(a+p))&1)==(j==k) for k,p in enumerate((5,6,3)))]
            assert len(table[b,2+j])==1
        assert len(table[b,0])*len(table[b,1])==2
    return table


def all_pivots_true():
    """All-negative exterior gauge with physical pins zero. Each first bank
    passes at its pivot. Each second bank has at most one high-lane one in
    the entire frame, so at least one of its two negative literals is true.
    Check the original numbered private extension for each possible truth."""
    first = {(1,a,b) for a,b in product((0,1),repeat=2)}
    second = {(0,1,0),(0,0,1),(0,1,1)}
    for decorated in (False,True):
        anchor,last,(rows,) = print_native(((1,2,3),),decorated)
        table = _private_truths(decorated)
        for triple in first|second:
            truth = sum(x<<j for j,x in enumerate(triple))
            bits = (None,)+triple+(0,)+table[truth]
            assert anchor==4 and len(bits)==last+1
            assert len(rows)==(25 if decorated else 19)
            assert all(any(bits[abs(x)]^(x<0) for x in row) for row in rows)


class CheckBundles:
    """One 30-bit integer per bundle. A single comparison of integers
    checks all thirty named observations of a link, including its phase."""

    def __init__(self,program):
        self.program = program
        job = program.prism()
        assert job.spare in (0,3)
        self.probe = job.probe
        self.links = np.asarray(job.checks,dtype=np.int32)
        self.V = v = job.circuit.variables
        assert len(self.links)==4*v+2 and v==9*program.m
        assert job.ground_factor==3**(3+job.spare)<<v
        c = nx.bipartite.color(job.prism)
        self.old = np.asarray([c[i] for i in range(len(c))], dtype=np.uint8)
        self.first = np.fromiter((c[x] for x,y in job.prism.edges()),dtype=np.uint8)
        self.rows = np.asarray(job.circuit.clauses,dtype=np.int32)-1
        assert self.rows.shape==(v,3)
        self.N = len(c)+12*len(self.first)
        assert self.N==342*program.m+38*(1+job.spare//3)
        assert np.unique(self.links[:,:2]).size==2*len(self.links)
        assert not (self.links[:,:2]==self.probe[0]).any()
        self.fills = calibration()
        print("blocks, logical names, free physical names, measured pairs, taps, lift exponent",
              program.m,self.N,30*self.N,30*len(self.links)+14,
              tuple(self.N+30*self.probe[0]+j for j in (29,30)),29*(self.N-len(self.links))-14,flush=True)

    def verify(self,sel,marked):
        v = self.V
        service = service_word(self.program,sel)
        assert service[self.program.marker-1]^self.program.inverted==marked
        truth = service[self.rows]
        assert np.all(truth.sum(axis=1)==1)
        requested = np.empty(len(self.first),dtype=np.int8)
        requested.fill(-1)  # calibration and spare edges stay unrestricted
        requested[3:3+2*v:2] = service
        requested[4:3+2*v:2] = 1-service
        requested[3+2*v:3+3*v] = 2+np.argmax(truth,axis=1)
        digits = np.array([[self.fills[b,k][0] for k in range(-1,5)] for b in (0,1)],dtype=np.uint16)
        wire = digits[self.first,1+requested]
        spins = np.empty(self.N,dtype=np.uint8)
        spins[:len(self.old)] = self.old
        spins[len(self.old):] = ((wire[:,None]>>np.arange(12,dtype=np.uint16))&1).ravel()
        # Physical bit j is at position j of this 30-bit bundle integer.
        # All unqueried higher lanes are zero except the last probe lane.
        named = spins.astype(np.uint32)
        site,phase = self.probe
        named[site] = phase | (marked<<29)
        # Physical addresses 1..N are fixed central first lanes. Free
        # bundles start at N+1. The other pins follow. All 30 signs in
        # every bundle are negative, so the parity offset is zero.
        assert np.count_nonzero(named >> 15) <= 1
        assert np.array_equal(np.bitwise_count(named)&1,spins)
        left,right,target = self.links.T
        assert np.array_equal(named[left]^named[right],target)
        z = int(named[site])
        assert all((((z>>j)^(z>>(j+1)))&1)==(phase if j==0 else 0) for j in range(0,28,2))
        assert (((z>>28)^(z>>29))&1)==marked
        return tuple((z>>j)&1 for j in (28,29))


def check(conflict,inv):
    s = one_variable(conflict)
    program = actual_program(s.N,s.clauses,inv)
    rec = data(SimpleNamespace(program=program))
    g = SignedGuard(rec,allow_rail_first=True)
    assert g.clauses==tuple(tuple(sorted(c,key=abs)) for c in s.clauses)
    from z3 import Bool, Or, Solver, sat, unsat
    p = [Bool("x%d"%j) for j in range(s.N)]
    solver = Solver()
    for c in s.clauses:
        solver.add(Or([p[abs(x)-1]==(x>0) for x in c]))
    words = []
    while solver.check()==sat:
        m = solver.model()
        v = tuple(int(bool(m.eval(x,model_completion=True))) for x in p)
        words.append(v)
        solver.add(Or([x!=bool(b) for x,b in zip(p,v,strict=True)]))
    assert solver.check()==unsat and len(words)==(2 if conflict else 98)
    sols = first_code(rec,g,words)
    assert len(set(sols))==len(sols)
    packing = CheckBundles(program)
    assert {v[:2] for v in words if len(set(v))>1}==(set() if conflict else {(1,0)})
    taps = Counter(packing.verify(sel,int(i!=0)) for i,sel in enumerate(sols))
    assert taps=={(0,0):1,(0,1):len(words)}
    print("conflict, inversion, membership counts, XOR counts, actual pairs",
          conflict,inv,Counter(int(rec.marker in w) for w in sols),(1,len(words)),taps,flush=True)


if __name__=="__main__":
    all_pivots_true()
    for conflict,inv in product((False,True),repeat=2):
        check(conflict,inv)
