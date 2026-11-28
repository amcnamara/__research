"""Check both native port sums, perfect updates, polymer factors and full lifted samples."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random
from types import SimpleNamespace

import networkx as nx

from affordable_source_cuts_on_walsh_expanders import edge_clauses, source_rows
from bounded_activity_chart_choice import partition_bounds
from sampling_the_rank_one_walsh_source import (
    COUNTS, PROPOSAL_SCALE, TOP, RankOneWalshLaw, edge_kernel, finish_pair,
    relative_pair_mass, sign, source_blocks)


def printed_edge_controls():
    rows = tuple(edge_clauses(2,0,0,1,False))
    names = [tuple(abs(v)-1 for v in row) for row in rows]
    corners = [tuple(int(v<0) for v in row) for row in rows]
    outcomes = kernels = 0
    for i,j in product(range(17),repeat=2):
        core = [int((pos%2 == 1) ^ (pos < 16-k)) for k in (i,j) for pos in range(32)]
        losses = []
        for left,right in product(range(2),repeat=2):
            word = core+[left,right]
            counts = [0]*4
            for (a,b,c), (x,y,z) in zip(names,corners):
                counts[(word[a]^x)+(word[b]^y)+(word[c]^z)] += 1
            v = counts[0]
            assert counts == [v,1536-3*v,3*v,512-v]
            assert v == 256+i*j*(right-left)
            losses.append(v)
            outcomes += 1
        for ratio in (F(1,2),F(1,7),F(2,3)):
            assert sum(ratio**v for v in losses) == edge_kernel(ratio,i,j)
            kernels += 1
    assert sum(COUNTS) == 1 << 32 and COUNTS[0] == comb(32,16)
    return outcomes, kernels


def conditional_controls():
    ratio = F(1,256)
    choices = list(product(range(17),repeat=2))
    comparisons = 0
    for left,right in (([0]*5,[0]*5), ([16]*5,[16]*5), ([1,2,3,4,5],[2,0,8,3,16])):
        def literal_kernel(i,j):
            return sum(ratio**v for v in (256-i*j,256,256,256+i*j))
        mass = [COUNTS[i]*COUNTS[j]*literal_kernel(i,j)*
                prod(literal_kernel(i,k) for k in left)*prod(literal_kernel(j,k) for k in right)
                for i,j in choices]
        total = sum(mass)
        probabilities = []
        for option, w in zip(choices,mass):
            relative = relative_pair_mass(ratio,option,left,right)
            assert relative == w/mass[-1]
            envelope = 1 if option == TOP else F(1,PROPOSAL_SCALE)
            assert relative <= envelope
            probabilities.append(envelope*(relative/envelope))
            comparisons += 1
        normalizer = sum(probabilities)
        assert [z/normalizer for z in probabilities] == [w/total for w in mass]
    class Fixed:
        def __init__(self, digit):
            self.digit = digit
        def getrandbits(self, bits):
            return self.digit*((1 << bits)-1)
        def randrange(self, end):
            return 0
    assert finish_pair(ratio,(15,16),[0]*5,[0]*5,Fixed(0)) == (15,16)
    assert finish_pair(ratio,(15,16),[16]*5,[16]*5,Fixed(1)) == TOP
    return comparisons


def connected_factors():
    neighbors = [{1},{0,2},{1}]
    r = F(1,128)
    law = SimpleNamespace(neighbors=neighbors,ratio=r)
    weights = {}
    for state in product(range(17),repeat=3):
        occupied = frozenset(i for i,s in enumerate(state) if s != 16)
        weight = prod(F(COUNTS[k],2) for k in state)
        weight *= prod(edge_kernel(r,i,j)/edge_kernel(r,16,16) for i,j in zip(state,state[1:]))
        weights[occupied] = weights.get(occupied,0)+weight
    activity = lambda c: RankOneWalshLaw.component_activity(law,c)
    cache = {s:activity(s) for s in weights if s and s != {0,2}}
    for support,w in weights.items():
        if support == {0,2}:
            assert w == cache[frozenset((0,))]*cache[frozenset((2,))]
        elif support:
            assert w == cache[support]
        else:
            assert w == 1
    exact = sum(weights.values())
    for budget in (0,1,2):
        low,high = partition_bounds(neighbors,cache.__getitem__,budget)
        assert low <= exact <= high
    return 17**3, len(weights)


def checked_lift(clauses, sources, full, decorated):
    assert all(full[i] == b for i,b in sources.items())
    cursor = max(sources)+1
    root = full[cursor]
    source_loss = native_loss = 0
    for row in clauses:
        v = root
        truth = [sources[abs(lit)] ^ (lit < 0) for lit in row]
        source_loss += int(not any(truth))
        for a in truth:
            nxt,r,z = (full[cursor+i] for i in (1,2,3))
            d = nxt^v
            native_loss += d*(1-a)+d*(1-r)+int(a == r == z == 0)
            cursor += 3
            if decorated:
                cursor += 1
                native_loss += int(v == nxt == full[cursor])
            v = nxt
        cursor += 1
        assert full[cursor] in (0,1)
        native_loss += int(v == root)
    assert len(full) == len(sources)+1+(10+3*decorated)*len(clauses)
    assert native_loss >= source_loss
    return source_loss,native_loss


def recovered_family():
    graph = nx.complete_graph(8)
    graph.remove_edges_from((i,i+1) for i in range(0,8,2))
    ordered = source_rows(graph,False)
    rng = Random(75803)
    variables = sorted({abs(l) for row in ordered for l in row})
    labels = variables[:]
    rng.shuffle(labels)
    transform = {v: dest*(-1 if rng.randrange(2) else 1) for v,dest in zip(variables,labels)}
    rows = [tuple(rng.sample([sign(v)*transform[abs(v)] for v in row],3)) for row in ordered]
    rng.shuffle(rows)
    rejected = 0
    for bad in (source_rows(graph,True), [tuple(-v for v in rows[0])]+rows[1:],
                [(-rows[0][0],-rows[0][1],rows[0][2])]+rows[1:]):
        try:
            source_blocks(bad)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError("invalid source survived a sign or cancellation test")
    results = []
    for decorated in (False,True):
        law = RankOneWalshLaw(rows,decorated)
        assert len(law.blocks) == 8 and len(law.edges) == 24
        factors,interval = law.partition_factors(F(1,1 << 120))
        assert factors[0] == (2,len(rows)+9) and factors[1][1] == len(rows)//4
        assert interval[0] == 1 and interval[1]/interval[0] <= 1+F(1,1 << 120)
        class ForceFirst(Random):
            def __init__(self):
                super().__init__(83617)
                self.used = False
            def randrange(self, stop, *args):
                if stop == PROPOSAL_SCALE+288 and not self.used:
                    self.used = True
                    return PROPOSAL_SCALE+9
                return super().randrange(stop,*args)
        replay = ForceFirst()
        mags = law.draw_magnitudes(replay)
        assert replay.used and mags == (16,)*8
        full = law.sample_exact(rng)
        sources = {v:full[v] for v in variables}
        scores = checked_lift(rows,sources,full,decorated)
        results.append((len(full),*scores))
    return len(rows),rejected,results


if __name__ == "__main__":
    print("literal four-port outcomes and kernel sums", *printed_edge_controls())
    print("pair probabilities and rejection envelopes", conditional_controls())
    print("magnitude states and defect supports", *connected_factors())
    print("relabeled clauses, rejected inputs, full bare/decorated words", recovered_family())
