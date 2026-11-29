"""Check phase contraction, separator bags and weights against independent uncontracted words."""

from collections import Counter
from itertools import combinations
from math import isqrt, prod
from random import Random

import networkx as nx

from average_and_pointwise_projective_support import registered_prime
from certified_phases_of_unrefined_planar_cubic_sat import (
    PhaseKernel, elimination_order, layered_decomposition, phase_core_score,
    phase_core_witness, phase_padded_score,
)
from check_balanced_incidence_projective_packing import physical
from check_input_pivots_for_projective_witness_tensors import literal_test, scramble
from check_planar_faces_of_projective_exact_cover import (
    compressed_print, direct_covers, logical_rows, reference_score, subdivided_octahedron,
)
from check_recovering_cubic_sat_words_from_independent_clause_tables import joined_prisms
from check_tree_contractions_of_planar_exact_cover_packets import tube
from counting_witnesses_from_prime_field_scores import padding_score
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def bags():
    counts=Counter()
    graphs = [g for g in nx.graph_atlas_g() if g and nx.is_connected(g) and nx.check_planarity(g)[0]]
    graphs.extend(nx.convert_node_labels_to_integers(nx.grid_2d_graph(a,b))
                  for a,b in ((3,9),(5,15),(10,10),(15,17)))
    graphs.extend((nx.star_graph(32),nx.path_graph(147),nx.octahedral_graph()))
    for g in graphs:
        decomp=layered_decomposition(g)
        assert nx.is_tree(decomp)
        assert max(len(data['bag']) for _,data in decomp.nodes(data=True))<=4*(isqrt(len(g)-1)+1)
        for v in g:
            vertices={j for j,data in decomp.nodes(data=True) if v in data['bag']}
            assert vertices and nx.is_connected(decomp.subgraph(vertices))
            counts["connected bag occurrences"]+=len(vertices)
        assert all(any({a,b}<=data['bag'] for _,data in decomp.nodes(data=True)) for a,b in g.edges)
        order=elimination_order(decomp)
        assert sorted(order)==sorted(g) and len(order)==len(set(order))
        counts["certified planar decompositions"]+=1
    return counts


def weighted_sum(words,weights,p):
    return sum(prod(w[(bits>>i)&1] for i,w in enumerate(weights)) for bits in words)%p


def logical():
    rng=Random(8710)
    counts=Counter()
    for n,base,trials in (
        (4,subdivided_octahedron(1),1024),
        (6,[tuple(v+1 for v in row) for row in joined_prisms(1)],180),
        (12,[tuple(v+1 for v in row) for row in joined_prisms(2)],30),
    ):
        for it in range(trials):
            # Exhaust all 256 sign systems modulo old-variable complements on the cube.
            gauges=[rng.randrange(2) for _ in range(n)]
            seen=set()
            signing=it
            rows=[]
            for row in base:
                out=[]
                for v in row:
                    flip=gauges[v-1]
                    if v in seen:
                        flip ^= signing&1
                        signing>>=1
                    seen.add(v)
                    out.append(-v if flip else v)
                rows.append(tuple(rng.sample(out,3)))
            rng.shuffle(rows)
            kernel=PhaseKernel(rows)
            expected=direct_covers(rows)
            total,witness,width=kernel.solve(witness=True)
            assert total==len(expected) and ((witness is not None)==bool(total))
            if witness:
                assert sum(x<<i for i,x in enumerate(witness)) in expected
            modulus=5+2*(it%2)
            weights=[(rng.randrange(modulus),rng.randrange(modulus)) for _ in range(n)]
            choice=elimination_order(layered_decomposition(kernel.graph)) if it%13==0 else None
            value,_,_=kernel.solve(weights,modulus,order=choice)
            assert value==weighted_sum(expected,weights,modulus)
            assert kernel.uncovered<=21*kernel.squares-84+66*kernel.minority
            assert kernel.graph.number_of_nodes()<=3*kernel.uncovered+1 and kernel.graph.number_of_edges()<=3*kernel.uncovered
            counts["direct Boolean assignments"]+=1<<n
            counts["independent signed residues"]+=1
    for length in (1,2,5,19,48,111):
        g,sets,_=tube(length)
        rows=logical_rows(g,sets)
        kernel=PhaseKernel(rows)
        total,word,width=kernel.solve(witness=True)
        assert total==3 and word and kernel.squares<=7 and kernel.uncovered<=12
        counts["long-tube raw incidences"]+=3*len(rows)
        counts["long-tube residual sites"]+=len(kernel.graph)
    for r in (2,4,9,16,32,64):
        rows=[tuple(v+1 for v in row) for row in joined_prisms(r)]
        kernel=PhaseKernel(rows)
        value,word,width=kernel.solve(witness=True)
        assert value==2**r+1 and word and width<=6
        counts["exponential-count raw incidences"]+=3*len(rows)
    return counts


def received_scores():
    rng=Random(622)
    counts=Counter()
    for rows in (subdivided_octahedron(1),[tuple(v+1 for v in row) for row in joined_prisms(1)],
                 logical_rows(*tube(1)[:2])):
        for case in range(3):
            signs=[rng.randrange(2) for _ in rows]
            source=[tuple(-v if signs[v-1]^(case!=0 and (j+i*7)%17==case) else v
                          for i,v in enumerate(row)) for j,row in enumerate(rows)]
            words=direct_covers(source)
            core,fields=physical(source,len(source),compact=True)
            names=range(1,len(fields)+1)
            coefficients=dict.fromkeys(names,(1,1))
            printed,labels,_,gauge=scramble(core,names,coefficients,rng)
            p=registered_prime(len(fields))
            witness=phase_core_witness(printed,sorted(labels.values()))
            assert bool(witness)==bool(words)
            if witness:
                assert literal_test(printed,witness)
                counts["verified full core rows"]+=len(printed)
            for trial in range(4):
                weights={v:(rng.randrange(p),rng.randrange(p)) for v in names}
                if trial==0:
                    weights=dict.fromkeys(names,(1,1))
                elif trial==1 and len(words)>1:
                    var=next(i for i in range(len(rows)) if 0<sum(w>>i&1 for w in words)<len(words))
                    pos=fields.index(var+1)+1
                    n1=sum(w>>var&1 for w in words)
                    weights=dict.fromkeys(names,(1,1))
                    weights[pos]=(n1,(n1-len(words))%p)
                    counts["all-nonzero cancellations"]+=1
                elif trial==2:
                    weights[1]=(0,1)
                want=reference_score(fields,weights,words,p)
                mapped={labels[v]:weights[v][::gauge[v]] for v in names}
                assert phase_core_score(printed,sorted(labels.values()),mapped,p)==want
                counts["scrambled core activity products"]+=len(names)
    base=subdivided_octahedron(1)
    changed=list(base)
    changed[0]=(-base[0][0],*base[0][1:])
    for rows in (base,changed):
        words=direct_covers(rows)
        core,fields=compressed_print(rows)
        n=len(fields)
        p=registered_prime(n)
        total=(n+16)**3
        complete=ternary_padded_formula(core,n,total,1)
        names=range(1,total+1)
        weights={v:(rng.randrange(1,p),rng.randrange(1,p)) for v in names}
        power=reference_score(fields,weights,words,p)*padding_score(p,list(weights.values())[n:])%p
        received,_,weights,_=scramble(complete,names,weights,rng)
        assert phase_padded_score(received,weights,p)==power
        counts["complete padded physical sites"]+=total
        counts["complete padded clauses read"]+=len(received)
    return counts


if __name__=='__main__':
    for check in (bags,logical,received_scores):
        print(check.__name__,dict(check()),flush=True)
