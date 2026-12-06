"""Literal connected odd covers and incumbent prices for residual phase factoring."""

from collections import Counter
from itertools import product
from random import Random

import networkx as nx

from binary_subclauses_by_the_signed_types_in_a_received_sat_prism import binary_word_by_type
from check_signed_three_state_phases_through_scrambled_prism_covers import cyclic_triple, growing_far_base, incidence_matrix
from check_two_sheet_roles_on_a_genuine_unsatisfiable_prism_base import occurrence_graph
from full_support_on_regular_column_directions import echelon
from gaussian_witnesses_on_signed_ordinary_triples import loss
from recovering_the_old_formula_from_signed_prism_conflicts import independent_majority_word
from three_state_phases_from_unordered_signed_sat_prism_clauses import three_state_word
from two_point_clause_roles_on_the_received_signed_sat_prism import signed_clause_types


def attached_cover(copies):
    """Threefold lift of 30k old rows with k disjoint unsatisfiable cores."""
    far = growing_far_base(1)
    join = far.index((10,11,12))
    cell = ((1,2,3),(2,1,3),(1,2,3),(-1,-2,-3),(-1,-2,-3))
    families = []
    offset = 0
    for _ in range(copies):
        for template, port, cross, nontrivial in ((far,10,join,True), (cell,3,2,False), (cell,3,2,False)):
            families.append((template, offset, port, cross, nontrivial))
            offset += max(abs(lit) for row in template for lit in row)
    base, lift = [], []
    for i,(template,start,port,cross,nontrivial) in enumerate(families):
        _, later, dest, _, _ = families[(i+1)%len(families)]
        types = signed_clause_types(template)
        for j,row in enumerate(template):
            old, lifted = [], [[],[],[]]
            for k,lit in enumerate(row):
                v = later + dest if j == cross and abs(lit)==port else start + abs(lit)
                sign = 1 if lit>0 else -1
                old.append(sign*v)
                for h in range(3):
                    s = (h + ((types[j]>>k)&1) - k) % 3 if nontrivial else h
                    lifted[h].append(sign*(3*(v-1)+1+s))
            base.append(tuple(old))
            lift.extend(map(tuple,lifted))
    return tuple(base), tuple(lift)


def orders_and_gauges(rows, seed):
    rng = Random(seed)
    sites = sorted({abs(lit) for r in rows for lit in r})
    switched = {v:name*rng.choice((-1,1)) for v,name in zip(sites,rng.sample(sites,len(sites)))}
    result = [tuple(switched[abs(lit)]*(1 if lit>0 else -1) for lit in rng.sample(r,3)) for r in rows]
    rng.shuffle(result)
    return tuple(result)


def finite_conditions():
    from factoring_the_remaining_three_state_conditions_in_signed_sat import factor_parameters, local_condition
    rng = Random(52510432)
    checked = 0
    for trial in range(180):
        d = trial % 5
        form = lambda:(rng.randrange(3),tuple(rng.randrange(3) for _ in range(d)))
        affine = {1:form(), 2:form()}
        signs = tuple(rng.randrange(2) for _ in range(3))
        # Choose the third site function so the actual row-sum equation holds.
        x,a = affine[1]
        y,b = affine[2]
        affine[3] = (sum(signs)-x-y)%3, tuple((-i-j)%3 for i,j in zip(a,b))
        row = tuple(zip((1,2,3),signs))
        for level in (None,0,1,2):
            constraint = local_condition(row,affine,level)
            normals, ok = constraint
            for z in product(range(3),repeat=d):
                values = {v:(o+sum(i*j for i,j in zip(n,z)))%3 for v,(o,n) in affine.items()}
                adjusted = {(values[v]-s)%3 for v,s in row}
                valid = len(adjusted)==3 if level is None else any((values[v]==level)^s for v,s in row)
                measured = tuple(sum(i*j for i,j in zip(n,z))%3 for n in normals) in ok
                assert measured == valid
                checked += 1
    # Independent local rank tables compared with unrestricted affine exhaustion.
    candidates=0
    for trial in range(160):
        d = 1+trial%5
        constraints=[]
        for _ in range(rng.randrange(1,9)):
            vectors=tuple(tuple(rng.randrange(3) for _ in range(d)) for _ in range(rng.randrange(1,3)))
            allowed={r for r in product(range(3),repeat=len(vectors)) if rng.choice((True,True,False))}
            constraints.append((vectors, allowed))
        def satisfies(z):
            return all(tuple(sum(i*j for i,j in zip(n,z))%3 for n in vecs) in allowed
                       for vecs,allowed in constraints)
        # local_condition ordinarily removes zero dimensions before the global step.
        simplified=[]
        for vecs,allowed in constraints:
            keep=[i for i,n in enumerate(vecs) if any(n)]
            projected={tuple(r[i] for i in keep) for r in allowed
                       if all(r[j]==0 for j,n in enumerate(vecs) if not any(n))}
            simplified.append((tuple(vecs[i] for i in keep),projected))
        z,_,_ = factor_parameters(simplified,d,3**d)
        brute = [a for a in product(range(3),repeat=d) if satisfies(a)]
        assert bool(brute) == (z is not None)
        if z is not None:
            assert satisfies(z)
        candidates += 3**d
    return checked,candidates


def cover_proofs():
    from factoring_the_remaining_three_state_conditions_in_signed_sat import factored_three_state_word
    from normal_satellite_algorithms import determinant_mod
    from check_two_sheet_roles_on_a_genuine_unsatisfiable_prism_base import minimal_seven_site_source
    core = minimal_seven_site_source()
    best = min((loss(core,dict(enumerate(b,1))),b) for b in product((0,1),repeat=7))
    assert best[0] == 1
    far = growing_far_base(1)
    join = far.index((10,11,12))
    lifted = cyclic_triple(far)
    kept = [r for i,r in enumerate(lifted) if i//3 != join]
    a=incidence_matrix(kept)
    stripped=[r[1:] for r in a]
    _,selected=echelon(zip(*stripped),len(stripped),3)
    assert len(selected)==35
    det=determinant_mod([stripped[i] for i in selected],3)
    assert det in (1,2)
    print("independent punctured 35-by-35 minor",selected,det,flush=True)
    results=[]
    for k in (1,2,4,7):
        base,q=attached_cover(k)
        assert len(base)==30*k and len(q)==90*k and nx.is_connected(occurrence_graph(q))
        assert set(Counter(abs(x) for r in q for x in r).values())=={5}
        assert all(tuple((1+(abs(x)-1)//3)*(1 if x>0 else -1) for x in row)==base[i//3]
                   for i,row in enumerate(q))
        for i in range(len(base)):
            for j in COLORS_3:
                assert {(abs(row[j])-1)%3 for row in q[3*i:3*i+3]}==set(COLORS_3)
        old_word={}
        for copy in range(k):
            start=18*copy
            old_word.update({start+i:bit for i,bit in enumerate(best[1],1)})
            old_word.update({start+i:1 for i in range(8,13)})
            old_word.update({start+i:b for i,b in zip(range(13,19),(1,0,1,1,0,1))})
        assert loss(base,old_word) == k
        log={}
        assert three_state_word(q,record=log) is None and log["free"]==6*k
        assert binary_word_by_type(q) is None
        old_loss=loss(q,independent_majority_word(q))
        assert old_loss>=3*k
        for seed,rows in ((0,q),(58311,orders_and_gauges(q,58311))):
            observed={}
            answer=factored_three_state_word(rows,record=observed)
            assert answer is not None and loss(rows,answer)==0
            one,=observed["components"]
            assert one["free"]==6*k and one["ranks"]==(1,)*(6*k) and one["level"] is None
            results.append((k,seed,one["trials"],old_loss))
    return results


COLORS_3 = range(3)


def common_level_controls():
    from factoring_the_remaining_three_state_conditions_in_signed_sat import factored_three_state_word
    from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
    from itertools import combinations
    # K4 forbids rainbow already on its four original triples. All-positive
    # rows admit a common threshold even when every pinned phase is zero.
    regular,_=regularize_five(tuple(combinations(range(1,5),3)))
    assert factored_three_state_word(regular,rainbow_only=True) is None
    log={}
    w=factored_three_state_word(regular,record=log)
    assert w is not None and loss(regular,w)==0 and all(w.values())
    # The inherited disjoint example distinguishes per-component levels from the former global trial cap.
    for k in (1,2,3,4):
        q=[]
        for j in range(k):
            r=tuple(range(3*j+1,3*j+4))
            q += [r]*3+[tuple(-i for i in r)]*2
        old={}
        w0=three_state_word(q,record=old,try_ordered=False)
        assert ((w0 is not None)==(k<=3)) and old.get("trials")=={1:2,2:5,3:14,4:None}[k]
        assert loss(q,factored_three_state_word(q))==0
    return len(regular),log


if __name__ == "__main__":
    print("finite row comparisons, unrestricted assignments",finite_conditions(),flush=True)
    print("weak common levels and previous disjoint controls",common_level_controls(),flush=True)
    print("connected high-nullity unsatisfiable-base comparisons",cover_proofs(),flush=True)
