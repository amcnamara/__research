"""Test the Boolean reduction on original raw names, independent scopes and both native prints."""

from collections import Counter
from itertools import combinations, product
from random import Random

from boolean_formulas_in_one_quaternary_tree import QuaternaryFormulaTree, balanced, clause_formula
from boolean_search_in_quaternary_additions import registered_packets
from check_sat_loss_at_five_row_junctions import print_native
from learning_quaternary_witness_codes import _native_lift


def score(rows, word, width):
    data = word.to_bytes((width+7)//8, "little")
    def truth(literal):
        i = abs(literal)-1
        return ((data[i//8] >> (i%8))&1) ^ (literal < 0)
    return sum(not any(truth(lit) for lit in row) for row in rows)


def residual(rows):
    registers, packets = registered_packets(rows)
    used_pairs, ports = set(), {}
    for v,(sites,_) in enumerate(packets):
        assert len(set(sites)) == 3
        for pair in combinations(sorted(sites),2):
            assert pair not in used_pairs
            used_pairs.add(pair)
        for e in sites:
            ports.setdefault(e,[]).append(v)
    assert all(len(points) >= 2 for points in ports.values())
    edges = [points for points in ports.values() if len(points) == 2]
    assert len(edges) == len(packets)-1
    adj = [[] for _ in packets]
    for u,v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen, todo = {0}, [0]
    for v in todo:
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    assert len(seen) == len(packets)
    return registers, Counter(len(points) for points in ports.values())


def agrees(clauses, names, bits, reference):
    truth = dict(zip(names, ((bits>>i)&1 for i in range(len(names)))))
    passes = all(any(truth[abs(x)] ^ (x < 0) for x in row) for row in clauses)
    return (passes if truth[names[-1]] else bits == 0) if reference else passes


def native_scores(rows, word, expected):
    checked = 0
    for decorated in (False,True):
        anchor,last,blocks = print_native(rows,decorated)
        for root in (0,1):
            physical = _native_lift(blocks,rows,word,anchor,root,decorated)
            assert score((row for block in blocks for row in block),physical,last) == expected
            checked += sum(map(len,blocks))
    return checked


def main():
    rng = Random(164)
    shapes = []
    raw_scores = microscopic = 0
    cases = (([(1,2,-3)],False),
             ([(1,1,1),(-1,-1,-1)],False),
             ([(1,1,1)],True),
             ([(1,1,1),(-1,-1,-1)],True),
             ([(1,2,3),(-1,2,3),(-2,3,1)],False))
    for case,(clauses,reference) in enumerate(cases):
        names, formula = clause_formula(clauses,reference=reference)
        tree = QuaternaryFormulaTree(names,formula)
        leaves = (len(tree.dummies)-6)//2
        assert len(tree.packets) == 12*leaves+22
        assert len(tree.rows) == 16*len(tree.packets)
        assert tree.names == 2*len(names)+52*leaves+98
        rows = [tuple(rng.sample(row,3)) for row in tree.rows]
        rng.shuffle(rows)
        registers,hist = residual(rows)
        assert set(registers) == set(tree.registers)
        assert hist[2] == len(tree.packets)-1
        assert sum(hist.values())-hist[2] == len(names)+len(tree.dummies)
        accepted = 0
        for bits in range(1 << len(names)):
            feasible = agrees(clauses,names,bits,reference)
            accepted += feasible
            high = rng.getrandbits(len(names))
            dummy = rng.getrandbits(2*len(tree.dummies))
            w = tree.lift(bits,high=high,dummy=dummy)
            assert tree.read(w) == bits and score(rows,w,tree.names) == 1-feasible
            raw_scores += len(rows)
            if case == 0 and bits in (0,4):
                microscopic += native_scores(rows,w,1-feasible)
        if reference:
            assert not score(rows,tree.lift(0),tree.names)
        # Rename the entire first source and check its actual lifted named assignment.
        if case == 0:
            ids = list(range(1,tree.names+1))
            rng.shuffle(ids)
            renamed = [tuple(ids[abs(l)-1]*(1 if l>0 else -1) for l in row) for row in rows]
            moved = sum(((w>>i)&1) << (v-1) for i,v in enumerate(ids))
            assert residual(renamed)[1] == hist and score(renamed,moved,tree.names) == 0
        shapes.append((len(rows),leaves,hist[2],accepted))
    assert [entry[-1] for entry in shapes] == [7,0,2,1,5]
    conjunctions = []
    for size in (2,4,8):
        names = list(range(1,size+1))
        tree = QuaternaryFormulaTree(names,balanced("and",names))
        assert len(tree.packets) == 12*size**2+22
        labels = range(1<<size) if size<=4 else (0,37,254,255)
        for bits in labels:
            w = tree.lift(bits,high=rng.getrandbits(size),dummy=rng.getrandbits(2*len(tree.dummies)))
            assert score(tree.rows,w,tree.names) == (bits != (1<<size)-1)
        conjunctions.append((size,len(tree.rows)))
    return shapes,raw_scores,microscopic,conjunctions


if __name__ == "__main__":
    print("source rows, projector leaves, residual edges, accepted low words; literal and native checks",
          main(),flush=True)
