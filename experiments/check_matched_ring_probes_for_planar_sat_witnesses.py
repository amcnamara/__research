"""Independent product, local-circuit, edit, entropy and complete literal witness controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, log, prod, sqrt
from random import Random

import networkx as nx
import numpy as np

from check_parsimonious_tubes_for_planar_cubic_sat import graph_of, sources
from check_sat_loss_at_five_row_junctions import print_native
from heralding_joint_words_on_planar_cubic_sat_rings import IndependentCells
from matched_ring_probes_for_planar_sat_witnesses import (
    LocalQubitCircuit, MatchedProbes, likely_witness, logarithmic_budget, nearby_witness, search_radius,
)
from parsimonious_tubes_for_planar_cubic_sat import ClauseTubes, force_zero_fixture, loss
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def distance(x,y):
    return sum(a != b for a,b in zip(x,y))


def entropy(probabilities):
    return -sum(p*log(p) for p in probabilities if p)


def product_controls():
    cnt = Counter()
    rng = Random(6827)
    c = 2*log(1.5)/log(3)
    for n in range(1,51):
        for a in range(n+1):
            for b in range(n-a+1):
                q = [a/n,b/n,(n-a-b)/n]
                assert sum(entropy((t,1-t)) for t in q)+1e-12 >= (1+c)*entropy(q)
                cnt["ternary entropy comparisons"] += 1
    repeated = ((1,2,3),)*3
    for rows in (*sources()[:3],repeated):
        m = len(rows)
        words = tuple(product((0,1),repeat=m))
        solutions = tuple(x for x in words if not loss(rows,x))
        failures = {x:tuple(sum(x[abs(v)-1] ^ (v < 0) for v in row)%2 == 0 for row in rows)
                    for x in words}
        for _ in range(40):
            q = tuple(F(rng.randrange(9),8) for _ in range(m))
            masses = {x:prod(p if b else 1-p for p,b in zip(q,x)) for x in words}
            delta = [sum(p for x,p in masses.items() if failures[x][j]) for j in range(m)]
            mgf = sum(p/2**sum(failures[x]) for x,p in masses.items())
            assert mgf**3 <= prod(1-F(7,8)*v for v in delta)
            assert sum(delta) >= sum(min(p,1-p) for p in q)
            cnt["exact weighted parity rows"] += len(masses)*m
            success = sum(masses[x] for x in solutions)
            if success:
                top = max(masses[x] for x in solutions)
                assert log(top)+1e-11 >= (1+1/c)*log(success)
                word,visits = likely_witness(rows,q,success**3)
                assert word in solutions and masses[word] == top and visits*top <= 1
                eps = F(1,2*m)
                reported = [min(1,max(0,p+rng.choice((-eps,eps)))) for p in q]
                smooth = [(p+eps)/(1+2*eps) for p in reported]
                result,_ = likely_witness(rows,smooth,(success/(1+2*eps)**m)**3)
                assert result in solutions
                cnt["original and smoothed product extractions"] += 2
            else:
                assert likely_witness(rows,q,F(1,2**(3*m)))[0] is None
            center = tuple(int(p+rng.choice((-F(1,8),F(1,8))) >= F(1,2)) for p in q)
            for h in range(3):
                near = sum(p for x,p in masses.items() if any(distance(x,w) <= h for w in solutions))
                if near:
                    rad = h+(47*logarithmic_budget(near)+120*h+6)//7
                    assert min(distance(center,w) for w in solutions) <= rad
                    assert nearby_witness(rows,center,rad) in solutions
                    cnt["rounded Hamming searches"] += 1
    p,atom = F(4,9),F(4,27)
    word,visits = likely_witness(repeated,[F(1,3)]*3,atom)
    assert not loss(repeated,word) and visits == 2 and abs(log(atom)/log(p)-(1+1/c)) < 1e-13
    for den in range(1,257):
        for num in range(1,den+1):
            b = logarithmic_budget(F(num,den))
            assert num*2**b >= den and (b == 0 or num*2**(b-1) < den)
            cnt["integer probability budgets"] += 1
    return cnt


def full_state(sites,layers,initial):
    """Independent explicit amplitude indexing, applying every gate on all active qubits."""
    shifts = {v:i for i,v in enumerate(sites)}
    state = np.array([prod(initial.get(v,(1,0))[(x >> i) & 1] for i,v in enumerate(sites))
                      for x in range(1 << len(sites))],dtype=complex)
    for layer in layers:
        for vs,gate in layer:
            updated = np.zeros_like(state)
            mask = sum(1 << shifts[v] for v in vs)
            labels = [sum(((k >> (len(vs)-1-j)) & 1) << shifts[v] for j,v in enumerate(vs))
                      for k in range(1 << len(vs))]
            for start in range(len(state)):
                if not start & mask:
                    idx = [start | label for label in labels]
                    updated[idx] = gate @ state[idx]
            state = updated
    return abs(state)**2


def circuit_controls():
    cnt = Counter()
    rng = Random(3916)
    single = (np.array([[1,1],[1,-1]])/sqrt(2), np.diag([1,1j]),
              np.array([[.6,-.8],[.8,.6]]))
    pair = (np.eye(4)[[0,1,3,2]], np.diag([1,1,1,1j]), np.eye(4)[[0,2,1,3]])
    for rows in sources()[:3]:
        tubes = ClauseTubes(rows,8)
        graph = graph_of(tubes.rows)
        for d in (0,1,2,3,4,7,10):
            probes = MatchedProbes(tubes,d)
            for residue in range(d+1):
                used = set()
                for ell in list(probes.levels)[residue::d+1]:
                    for v in range(len(rows)):
                        node = probes.site(v,ell)
                        ball = set(nx.single_source_shortest_path_length(graph,node,cutoff=d))
                        assert used.isdisjoint(ball) and len(ball) <= 6*d+4
                        used.update(ball)
                        cnt["independent cone vertices"] += len(ball)
        for trial in range(10):
            depth = rng.randrange(2,6)
            probes = MatchedProbes(tubes,depth)
            root = probes.site(trial%len(rows),probes.levels.start)
            sites = [v for v,_ in sorted(nx.single_source_shortest_path_length(graph,root).items(),
                                         key=lambda item:(item[1],item[0]))][:9]
            edges = list(graph.subgraph(sites).edges())
            initial = {v:rng.choice(((1,0),(0,1),(.6,.8j))) for v in sites}
            layers = []
            for _ in range(depth):
                rng.shuffle(edges)
                used = set()
                layer = []
                for v,w in edges:
                    if v not in used and w not in used and rng.randrange(3):
                        layer.append(((v,w),rng.choice(pair)))
                        used.update((v,w))
                layer.extend(((v,),rng.choice(single)) for v in sites if v not in used)
                layers.append(layer)
            full = full_state(sites,layers,initial)
            local = LocalQubitCircuit(graph,layers,initial)
            for i,v in enumerate(sites):
                actual = sum(p for x,p in enumerate(full) if (x >> i) & 1)
                assert abs(local.probability_one(v)-actual) < 1e-12
                cnt["complete circuit outcome comparisons"] += len(full)
            cnt["noncommuting schedules"] += 1
    return cnt


def correlated_bands():
    cnt = Counter()
    rng = Random(91552)
    for colors in (1,2,3,5):
        for band in (3*colors,16*colors+1):
            # Each group of up to "colors" adjacent sites shares a private coin.
            # Selected levels in the same residue class use different coins.
            costs = {0:F(1)}
            for t in range(1,5):
                blocks = []
                mean = 0
                for start in range(0,band,colors):
                    n = min(colors,band-start)
                    plus = rng.randrange(n+1)
                    prob = F(rng.randrange(9),8)
                    blocks.append((n,plus,prob))
                    mean += prob*plus+(1-prob)*(n-plus)
                # Either tie direction may be returned using a one-eighth approximation.
                round_up = mean/band + rng.choice((-F(1,8),F(1,8))) >= F(1,2)
                assert (mean if round_up else band-mean) >= F(3*band,8)
                for n,plus,prob in blocks:
                    if not round_up:
                        plus = n-plus
                    updated = Counter()
                    for k,mass in costs.items():
                        updated[k+plus] += mass*prob
                        updated[k+n-plus] += mass*(1-prob)
                    costs = updated
                partial = 0
                for h in range(t*band+1):
                    partial += costs.get(h,0)
                    assert partial**colors <= 2**h*F(13,16)**(t*band)
                    if not h:
                        assert partial**colors <= F(5,8)**(t*band)
                    cnt["correlated radial tail inequalities"] += 1
    cells = IndependentCells(sources()[0])
    m = len(cells.rows)
    free = [i for i in range(m) if cells.readout[i+1][0] is not None]
    fixed = list(cells.bits((0,)*cells.count))
    count = 0
    for values in product((0,1),repeat=len(free)):
        for i,b in zip(free,values):
            fixed[i] = b
        count += not loss(cells.rows,fixed)
    assert count == 2**cells.count and F(count,2**len(free)) == F(1,2**(3*cells.count))
    cnt["shared-seed product controls"] += 2**len(free)
    return cnt


def native_words(rows,word):
    clauses = [tuple(-v if bit else v for v,bit in zip(row,bad))
               for row in rows for bad in product((0,1),repeat=3) if sum(bad) != 1]
    old = sum(b << i for i,b in enumerate(word))
    total = 0
    for decorated,root in product((False,True),(0,1)):
        anchor,last,blocks = print_native(clauses,decorated)
        native = lift_word(clauses,old,decorated,root,False)
        assert native % (1 << len(word)) == old and (native >> (anchor-1)) & 1 == root
        packed = native.to_bytes((last+7)//8,"little")
        def literal(v):
            byte,shift = divmod(abs(v)-1,8)
            return ((packed[byte] >> shift) & 1) ^ (v < 0)
        for block in blocks:
            for row in block:
                assert any(literal(v) for v in row)
            total += len(block)
    return total


def geometry_and_edits():
    cnt = Counter()
    rows,only = force_zero_fixture()
    assert nx.check_planarity(graph_of(rows))[0]
    assert [x for x in product((0,1),repeat=len(rows)) if not loss(rows,x)] == [only]
    for length in (1,7,16,49):
        tubes = ClauseTubes(rows,length)
        probes = MatchedProbes(tubes,0)
        good = tubes.extend(only)
        for s in (1,3,7,len(rows)):
            active = set(range(s))
            sites = {i+1 for i in active}
            for j,row in enumerate(rows):
                for i,v in enumerate(row):
                    if abs(v)-1 in active:
                        sites.update(ring[i] for ring in tubes.rings[j])
            total = len(sites)
            assert total == s*(1+3*length)
            def prob(v):
                if v not in sites:
                    return F(good[v-1])
                return F(1 if good[v-1] else 3,4)
            means = probes.average_marginals(prob)
            center = tuple(int(p >= F(1,2)) for p in means)
            assert distance(center,only) == s
            for h in sorted({0,1,length,total//3,total//2,total}):
                tail = F(sum(comb(total,j)*3**j for j in range(h+1)),4**total)
                radius = search_radius(len(rows),length,0,h,tail)
                assert radius >= s and probes.recover(prob,edits=h,probability=tail) == only
                # A list of t changed bits has a known exact binomial lower tail.
                for t in range(1,s+1):
                    number = t*length
                    partial = F(sum(comb(number,j)*3**j for j in range(min(number,h)+1)),4**number)
                    bound = 2**h*F(13,16)**number
                    assert tail <= partial and partial <= bound and tail <= 3**t*bound
                    cnt["exact branch and edit tails"] += 1
                cnt["unique-word recoveries"] += 1
    for rows in sources():
        sols = [w for w in product((0,1),repeat=len(rows)) if not loss(rows,w)]
        tubes = ClauseTubes(rows,18)
        graph = graph_of(tubes.rows)
        probes = MatchedProbes(tubes,1)
        if not sols:
            assert probes.recover(lambda v:F(1,2),edits=0,probability=F(1,1024)) is None
            continue
        good = tubes.extend(sols[0])
        # At every marked layer corrupt the same original bit. Each modal center is illegal.
        affected = {probes.site(0,ell) for ell in probes.levels}
        middle = {v:(0,1) if (b ^ (v in affected)) else (1,0) for v,b in enumerate(good,1)}
        layers = [[((v,),np.diag([1,1j])) for v in affected]]
        circuit = LocalQubitCircuit(graph,layers,middle)
        def reported(v):
            return max(0,min(1,circuit.probability_one(v)+(1 if v%2 else -1)/8))
        center = tuple(int(p >= .5) for p in probes.average_marginals(reported))
        assert loss(rows,center) and len(affected) == len(probes.levels)
        word = probes.recover(reported,edits=len(affected),probability=1)
        assert word in sols and not loss(tubes.rows,tubes.extend(word))
        cnt["perfect numbered native clauses"] += native_words(tubes.rows,tubes.extend(word))
        cnt["complete printed words"] += 4
    return cnt


if __name__ == "__main__":
    for check in (product_controls,circuit_controls,correlated_bands,geometry_and_edits):
        print(check.__name__,dict(check()),flush=True)
