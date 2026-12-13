"""Compare signs from the actual two splits. Large physical multiplicities stay symbolic."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from sys import argv
from types import SimpleNamespace
import networkx as nx

from check_both_cubic_flow_markers_by_complement_cycles import dimensions,digest
from check_recognized_cubic_prism_superpositions import mixed,scrub
from check_the_coupled_prism_controls_and_the_six_cycle_rule import controls,rows
from classical_selector_comparisons_on_coupled_flows import SelectorSystem
from coupled_flows_from_the_numbered_prism_marker import CoupledGuard
from deciding_the_coupled_marker_on_recognized_cubic_reductions import Marker,read
from matching_tips_across_different_coupled_cubic_ring_orders import scrambled
from recovering_a_coupled_flow_through_petersen_six_terminals import hull
from numbered_comparison_runs_at_the_coupled_coloring_guard import Layout,compile_program,acquire,verify_return


class Tape:
    """Hit the rare branch deterministically, checking both integer denominators."""
    def __init__(self,steps):
        self.steps = list(steps)

    def randrange(self,n):
        h,x = self.steps.pop(0)
        assert n==h and 0<=x<n
        return x

    def getrandbits(self,n):
        assert n==1
        return 1


def check_ground(model,total):
    w = model.unit
    if total==0:
        assert model.floor_bit(Tape([]))==0
        return
    # unmarked on the first w+1 tickets of the inner uniform choice
    for index,expected in ((0,0),(w,0),(w+1,1),(w*total,1)):
        tape = Tape([(1+w,0),(1+w*total,index)])
        assert model.floor_bit(tape)==expected and not tape.steps
    assert model.floor_bit(Tape([(1+w,w)]))==1
    assert Fraction(1,1+w)*Fraction(1+w,1+w*total)==Fraction(1,1+w*total)


def service(n,f,inv,expected):
    program = compile_program(n,f,inv)
    rec = acquire(program)
    layout = Layout(program.m)
    m = len(rec.triples)
    result = read(rec)
    guard = result.guard
    v = len(guard.graph)
    assert (result.colors is not None)==expected
    assert guard.n==n and guard.unit==55902**(2*v)
    assert Counter(map(frozenset,f))==Counter(map(frozenset,guard.clauses))
    ids = result.witness()
    assert verify_return(program,ids,expected)==(0,int(expected))
    # The raw marker's membership is reversed on the second input.
    assert len(ids)*3==m and (rec.marker in ids)==expected^inv
    assert all(len({rec.triples[j][k] for j in ids})==m//3 for k in range(3))
    assert result.floor_bit(Random(18))==expected
    system = SelectorSystem(guard)
    assert system.density()==(9*v//2,v+2,3*v+3)
    if v==12:
        assert dimensions(m)==(4183788536,6,2115208315)
        assert m==470988 and system.network.ranks==(18,)
        count = sum(not system.failure(w) for w in range(1<<system.dimension))
        if 'polar' in argv:
            assert count==system.count
        assert count==36*expected
        check_ground(result,count)
        # Exercise the exact_pair wiring on tiny *test* weights. No large Gibbs
        # powers or original lane objects have been allocated here.
        rec.unit = 6
        rec.fiber = SimpleNamespace(logical_count=2)
        rec.law = SimpleNamespace(q=Fraction(1,2))
        tape = Tape([(7,0)]+([(1+guard.unit,1)] if expected else []))
        assert result.exact_xor(rec,tape)==(1,1^expected) and not tape.steps
        stamp = digest(rec)
        assert stamp.startswith('f82ac77f672e446c' if expected else '3f78b4123dad2caf')
    else:
        stamp = "large"
    print("V n clauses services inverted activation membership density exponents digest",
          v,n,len(f),m,int(inv),int(expected),int(rec.marker in ids),system.density(),dimensions(m),stamp,flush=True)
    print('bundles, comparisons, addresses',layout.n,30*layout.links+14,layout.local(inv)[1],flush=True)


def signed(g,yes):
    n,f = rows(len(g),sorted(tuple(sorted(e)) for e in g.edges))
    # Same signed input as the front end of the two-way marker, before its expansion.
    result = Marker(CoupledGuard.from_clauses(f))
    assert bool(result.colors)==yes
    guard = result.guard
    if yes:
        for k in (0,guard.unit-1):
            primary = guard.lift(tuple(result.colors[e] for e in guard.edges),k)
            assert all(any(bool(primary[abs(x)-1])==(x>0) for x in r) for r in f)
    print("signed V primary rows activation",len(g),n,len(f),yes,flush=True)


def main():
    for ((v,e),yes),inv in product(zip(controls(),(True,False)),(False,True)):
        service(*rows(v,e),inv,yes)
    if "large" in argv:
        g = scrub(scrambled(4),912)
        for inv in (False,True):
            service(*rows(len(g),sorted(tuple(sorted(e)) for e in g.edges)),inv,True)
    for no in (False,True):
        b = nx.petersen_graph() if no else nx.cycle_graph(10)
        if not no:
            b.add_edges_from((i,i+5) for i in range(5))
        signed(scrub(hull(b),910),not no)
        if "large" in argv:
            signed(scrub(hull(mixed(4,no)),93),not no)


if __name__=="__main__":
    main()
