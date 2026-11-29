"""Independently check the fixed degree padding, LP budget and physical half-cliques."""

import shutil
import subprocess
import tempfile
from itertools import chain, combinations, product
from random import Random

from check_clique_permissions_on_a_three_occurrence_cover import old_loss
from clique_permissions_on_a_three_occurrence_cover import CliqueNetwork, PermissionHost, truth
from half_clique_on_an_almost_regular_degree_sequence import (
    absent_from_positive_neighbors, adjacency, cubic_bipartite, fixed_degree_padding,
    half_independent, regular_half, twice_cover_lp,
)


def independent(graph,selected):
    group = set(selected)
    return all(not graph[v] & group for v in group)


def max_word(graph):
    for size in reversed(range(len(graph)+1)):
        for word in combinations(range(len(graph)),size):
            if independent(graph,word):
                return word
    raise AssertionError("empty set is independent")


def complete_graph_checks():
    regular = almost = lp_words = edges = positive = negative = 0
    for n in (2,4,6):
        pairs = tuple(combinations(range(n),2))
        for mask in range(1 << len(pairs)):
            graph = adjacency(n,(p for i,p in enumerate(pairs) if mask >> i & 1))
            degrees = [len(row) for row in graph]
            low,high = min(degrees),max(degrees)
            if high-low > 1:
                continue
            true = any(independent(graph,s) for s in combinations(range(n),n//2))
            if low == high:
                answer = regular_half(graph)
                assert (answer is not None) == true
                if true:
                    assert len(answer) == n//2 and independent(graph,answer)
                regular += 1
            answer,(lp,_,_,depth) = half_independent(graph)
            assert (answer is not None) == true and depth <= n-lp
            if true:
                assert len(answer) == n//2 and independent(graph,answer)
                positive += 1
            else:
                negative += 1
            if high == low+1:
                bound = degrees.count(low)//high
                if low:
                    bound = min(bound,degrees.count(high)//low)
                assert n-lp <= bound
            for a,b in pairs:
                absent = absent_from_positive_neighbors(a,b,n,lambda u,v:v not in graph[u],degrees[a])
                assert absent == (b in graph[a])
                edges += 1
            almost += 1
            if n <= 4:
                actual = min(sum(x) for x in product(range(3),repeat=n)
                             if all(x[a]+x[b] >= 2 for a,b in pairs if b in graph[a]))
                assert lp == actual
                lp_words += 3**n
    return regular,almost,lp_words,edges,positive,negative


def padding_checks():
    rng = Random(3033)
    graphs = [adjacency(4,combinations(range(4),2)),adjacency(6,cubic_bipartite(6))]
    n = 6
    edges = tuple(combinations(range(n),2))
    for subset in combinations(edges,3*n//2):
        graph = adjacency(n,subset)
        if all(len(r) == 3 for r in graph):
            graphs.append(graph)
    cases = lifted = popped = branched = scored = 0
    for i,source in enumerate(graphs):
        n = len(source)
        maximum = max_word(source)
        for k in range(n//2+1):
            padded,labels,filler = fixed_degree_padding(source,k)
            assert [len(r) for r in padded] == [2]*(3*n)+[3]*(9*n)
            assert len(filler) == 6*n-k and independent(padded,filler)
            if len(maximum) >= k:
                word = tuple(labels[v] for v in maximum[:k])+filler
                assert len(word) == 6*n and independent(padded,word)
                lifted += 1
                if i in (0,1) and k in (1,2):
                    network = CliqueNetwork(len(padded),len(word))
                    bits = network.evaluate({v+1 for v in word})
                    assert all(sum(truth(bits,v) for v in row) == 1 for row in network.rows)
                    assert all(not bits[site] or b-1 not in padded[a-1]
                               for site,(a,b) in zip(network.edge_bits,network.edges))
                    scored += len(network.rows)
            if i <= 2 or (k == n//2 and i % 20 == 7):
                answer,(lp,nodes,splits,depth) = half_independent(padded)
                assert (answer is not None) == (len(maximum) >= k)
                assert len(padded)-lp <= n
                if answer is not None:
                    decoded = [j for j,v in enumerate(labels) if v in answer]
                    assert len(decoded) >= k and independent(source,decoded)
                popped += nodes
                branched += splits
            cases += 1
    for d in range(2,9):
        for copies in (2,4,6):
            n = copies*(2*d-1)
            graph = adjacency(n,((i*(2*d-1)+a,i*(2*d-1)+b) for i in range(copies)
                                 for a in range(d-1) for b in range(d-1,2*d-1)))
            assert n-twice_cover_lp(graph,set(range(n))) == copies
    bigger,labels,rest = fixed_degree_padding(graphs[0],1,power=2)
    assert len(bigger) == 48**2 and sum(len(row)==2 for row in bigger) == 12
    assert independent(bigger,[labels[rng.randrange(4)],*rest])
    return len(graphs),cases,lifted,popped,branched,scored,21,len(bigger)


def physical_controls():
    executable = shutil.which("z3")
    if not executable:
        raise RuntimeError("z3 required for literal endpoint controls")
    n = 8
    left,right = (0,2,4,6),(1,3,5,7)
    yes_graph = adjacency(n,((a,b) for i,a in enumerate(left) for j,b in enumerate(right)
                             if j != (i+1)%4 and (a,b) != (0,1)))
    no_graph = adjacency(n,(e for group in (range(4),range(4,8)) for e in combinations(group,2)
                            if e != (0,1)))
    host = PermissionHost(n,n//2)
    checked = scored = 0
    for graph,wanted in ((yes_graph,True),(no_graph,False)):
        assert [len(r) for r in graph] == [2,2,3,3,3,3,3,3]
        choice,_ = half_independent(graph)
        assert (choice is not None) == wanted
        bits = [int(b-1 not in graph[a-1]) for a,b in host.network.edges]
        pins = list(host.printed_permissions(bits))
        size = len(host.fields)+3*len(bits)
        count = len(host.clauses)+len(pins)
        with tempfile.NamedTemporaryFile(mode="w",suffix=".cnf") as file:
            file.write(f"p cnf {size} {count}\n")
            file.writelines(f"{a} {b} {c} 0\n" for a,b,c in chain(host.clauses,pins))
            file.flush()
            result = subprocess.run([executable,"-dimacs",file.name],check=True,
                                    capture_output=True,text=True).stdout.splitlines()
        assert result[0] == ("s SATISFIABLE" if wanted else "s UNSATISFIABLE")
        checked += count
        if wanted:
            direct = host.lift({v+1 for v in choice})
            direct.extend([0]*(3*len(bits)))
            solver = bytearray(size+1)
            signs = [int(v) for line in result[1:] if line.startswith("v ") for v in line[2:].split()]
            assert {abs(v) for v in signs if v} == set(range(1,size+1))
            for v in signs:
                if v:
                    solver[abs(v)] = int(v>0)
            assert old_loss(chain(host.clauses,pins),direct) == old_loss(chain(host.clauses,pins),solver) == 0
            scored += 2*count
    return checked,scored


if __name__ == "__main__":
    print("regular graphs, degree-spread-one graphs, half-integral words, local complements, YES/NO",
          complete_graph_checks(),flush=True)
    print("sources, padded graphs, lifted half sets, LP nodes/splits, fixed network rows, sharp deficits, padded side",
          padding_checks(),flush=True)
    print("literal decisions and full model rows on the identical labelled sequence",physical_controls())
