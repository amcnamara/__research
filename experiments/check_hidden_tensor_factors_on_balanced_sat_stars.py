"""Recover hidden factors at growing width, and rescore actual original and microscopic words."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random

import numpy as np

from balanced_sat_stars_on_hidden_two_factor_products import balanced_roots,planted_source
from check_sat_loss_at_five_row_junctions import print_native
from check_tensor_products_of_small_pauli_line_tests import packed
from check_unconditioned_three_occurrence_native_sources import transformed
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities,infer,verify
from recovering_small_tensor_factors_from_signed_stars import recover_from_commutations,recover_printed_word,recover_word,solve_signs
from rounding_named_pauli_clause_measurements import lines,multiply,ordinary_loss,symplectic
from rounding_products_of_contextual_pauli_lines import local_sign_tables


def fresh_name_word(word,gauge):
    return {v:word[abs(image)]^(image<0) for v,image in gauge.items()}


def miss_mark(mark,old):
    wants = []
    for p,a,b in mark:
        wants.append(1^(p<0)^(a<0)^(b<0)^old[abs(a)]^old[abs(b)])
    return wants[0]!=wants[1]


def quartet_checks(clauses):
    tested = 0
    for start in range(0,len(clauses),120):
        for j in range(30):
            group = [clauses[start+30*i+j] for i in range(4)]
            assert len({tuple(abs(x) for x in row[1:]) for row in group})==1
            masks = {sum((x<0)<<i for i,x in enumerate(row)) for row in group}
            assert len(masks)==4 and len({m.bit_count()%2 for m in masks})==1
            tested += 1
    return tested


def partial_word_controls():
    outcomes = []
    for n,repeats in ((3,1),(4,48),(6,2)):
        rows,dirs,plant,marks,bulk = planted_source(n,bulk_copies=repeats)
        actual,gauge = transformed(rows,Random(6410+n))
        word,k,price,initial = recover_word(actual)
        restored = fresh_name_word(word,gauge)
        cost = ordinary_loss(actual,word)
        missed = sum(miss_mark(record,restored) for record in marks)
        assert k==n and 20*initial>=bulk and cost<=initial<=price<=F(2,25)*len(rows)
        assert ordinary_loss(rows,restored)==cost and ordinary_loss(rows,plant)==0
        assert cost*32<3*len(rows)
        if repeats==48:
            assert bulk>9*len(rows)/10
        endpoints = Counter(x for row in rows for x in row[1:])
        assert all(c==endpoints[-v] for v,c in endpoints.items())
        outcomes.append((2*n,len(rows),bulk,initial,cost,missed,len(marks),quartet_checks(rows)))
    return outcomes


def actual_native():
    rows,_,_,_,_ = planted_source(3,bulk_copies=1)
    results = []
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        observed,_ = transformed([row for block in blocks for row in block],Random(7151+decorated))
        del blocks
        raw,k,price,initial = recover_printed_word(observed)
        loss = ordinary_loss(observed,raw)
        assert k==3 and loss<=initial<=price and 32*loss<3*len(rows)
        results.append((len(observed),loss))
        del raw,observed
    return results


def commutation_recovery():
    rng = Random(98714)
    names_checked = 0
    samples = 0
    for n in (3,4,5):
        vectors = []
        for i in range(n):
            for a in range(1,16):
                v = [0]*n
                v[i] = a
                vectors.append(tuple(v))
        for i,j in combinations(range(n),2):
            for a,b in product(range(1,16),repeat=2):
                v = [0]*n
                v[i],v[j] = a,b
                vectors.append(tuple(v))
        vectors = [(0,)*n,*vectors]
        # Add a radical plane of commuting spectators and hide the register by symplectic shears.
        width = 2*n+3
        shears = [rng.randrange(1,4**width) for _ in range(11)]
        table = {}
        old = {}
        for i,digits in enumerate(vectors):
            for copy in range(1+(i%17==0)):
                p = packed(digits,2)
                x,z = divmod(p,1<<(2*n))
                p = (x<<width) | z | (rng.randrange(8)<<(2*n))
                for t in shears:
                    if symplectic(p,t,width):
                        p ^= t
                name = 10+2*i+copy
                table[name] = p,rng.randrange(2)
                old[name] = digits
        found = recover_from_commutations(width,table)
        names = list(table)
        assert all(sum(x!=0 for x in found[v])==sum(x!=0 for x in old[v]) for v in names)
        for _ in range(5000):
            v,w = rng.sample(names,2)
            assert sum(symplectic(a,b,2) for a,b in zip(found[v],found[w]))%2==symplectic(table[v][0],table[w][0],width)
            samples += 1
        names_checked += len(names)
    return names_checked,samples


def general_inference_on_core():
    # Complete anonymous 15-point local line systems plus all their two-block defining products.
    n = 3
    ids = {}
    def site(e):
        if e not in ids:
            ids[e] = len(ids)+1
        return ids[e]
    pure = {(i,a):tuple(a if t==i else 0 for t in range(n)) for i in range(n) for a in range(1,16)}
    raw = []
    for i in range(n):
        for a,b,c,h in lines(2):
            raw.append((site(pure[i,a]),site(pure[i,b]),(-1)**(1^h)*site(pure[i,c])))
    for i,j in combinations(range(n),2):
        for a,b in product(range(1,16),repeat=2):
            left,right = pure[i,a],pure[j,b]
            mixed = tuple(x^y for x,y in zip(left,right))
            raw.append((site(left),site(right),-site(mixed)))
    observed,_ = transformed(raw,Random(18210))
    width,ops = infer(observed)
    assert width==6 and verify(observed,full_literal_parities(observed),width,ops)
    found = recover_from_commutations(width,ops)
    split = solve_signs(observed,found)
    recovered = {v:(packed(a,2),bit) for v,(a,bit) in split.items()}
    assert verify(observed,full_literal_parities(observed),6,recovered)
    return len(observed),len(split),width


def incompatible_three_readouts():
    # Try separate scalar maps at the fixed second line's three positions.
    elimination = {}
    m = 0
    witness = None
    for a,b,c,h in lines(2):
        for u,v,w in ((a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)):
            mask = (1<<u)|(1<<(16+v))|(1<<(32+w))
            path = 1<<m
            rhs = h
            m += 1
            while mask:
                j = mask.bit_length()-1
                if j not in elimination:
                    elimination[j] = mask,rhs,path
                    break
                old,t,certificate = elimination[j]
                mask ^= old
                rhs ^= t
                path ^= certificate
            if not mask and rhs and (witness is None or path.bit_count()<witness.bit_count()):
                witness = path
    assert witness is not None and m==90
    # Four anchor matchings compare all products to a common one, on a connected odd graph.
    roots = balanced_roots()
    base = set(roots[0])
    edges = {tuple(sorted(e)) for match in roots for e in match}
    assert all(base&set(other) for other in roots[1:]) and {(0,1),(1,2),(0,2)}<=edges
    return m,witness.bit_count(),len(edges)


def exact_three_readout_price():
    # Gauge the first map by one common character. Every remaining map in its Clifford
    # orbit has the same optimized score because the other two maps may be changed too.
    free = [p for p in range(1,16) if p not in (1,2,4,8)]
    unseen = {sum(((m>>i)&1)<<p for i,p in enumerate(free)) for m in range(1<<len(free))}
    second = 1-2*((np.arange(1<<15)[:,None]>>np.arange(15))%2).astype(np.int16)
    maxima = Counter()
    representatives = 0
    while unseen:
        first = min(unseen)
        orbit = set(local_sign_tables(2,first))
        assert orbit<=unseen
        unseen.difference_update(orbit)
        matrix = np.zeros((15,15),dtype=np.int16)
        for b,c in combinations(range(1,16),2):
            if not symplectic(b,c,2):
                a = b^c
                entry = 1-2*(((first>>a)&1)^(multiply(a,b,2)//2))
                matrix[b-1,c-1] = matrix[c-1,b-1] = entry
        # For each choice of the second map, optimize the third coordinate by its sign.
        best = int(np.abs(second@matrix).sum(axis=1).max())
        maxima[best] += len(orbit)
        representatives += 1
    assert maxima=={46:720,50:1008,54:320}
    return representatives,dict(sorted(maxima.items())),(90-max(maxima))//2


if __name__=="__main__":
    print("Three-readout equations, contradiction support and distinct anchor edges",incompatible_three_readouts())
    print("Local role orbits, optimized score distribution and exact failed equations",exact_three_readout_price())
    print("Anonymous full core, recovered variables and minimum qubits",general_inference_on_core())
    print("Signed spectator names and global shear commutation checks",commutation_recovery())
    print("Minimum width, original rows, contextual bulk, costs, missed marks and quartets",partial_word_controls())
    print("Received physical rows and losses after recovering the hidden calibration",actual_native())
