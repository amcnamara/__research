"""Test the previous phase routines on an exact low-dimensional projection of the real print."""

from collections import Counter
from itertools import combinations, product

from check_the_received_matching_inverse_on_scrambled_fixed_phase_sat import connected_modules
from factoring_the_remaining_three_state_conditions_in_signed_sat import factor_parameters, local_condition
from five_use_sat_with_the_received_majority_rainbow_gauge import fixed_block
from full_support_on_regular_column_directions import echelon
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import element_scopes


def rank_mod_three(names, rows):
    """Least-column elimination over F3 with disjoint one- and two-coefficient bit sets."""
    basis = {}
    for row in rows:
        one = two = 0
        for column in row:
            bit = 1<<column
            if one&bit:
                one ^= bit
                two |= bit
            elif two&bit:
                two ^= bit
            else:
                one |= bit
        while one|two:
            pivot = (one|two)&-(one|two)
            if two&pivot:
                one,two=two,one
            if pivot not in basis:
                basis[pivot]=one,two
                break
            two_added,one_added=basis[pivot]
            old,new=one|two,one_added|two_added
            one,two=((one&~new)|(one_added&~old)|(two&two_added),
                     (two&~new)|(two_added&~old)|(one&one_added))
    assert len(basis)<=names
    return len(basis)


def affine_rank_checks():
    for d in (1,2,3):
        b=fixed_block(d)
        rank=rank_mod_three(len(b.phases),(tuple(abs(x)-1 for x in r) for r in b.rows))
        assert rank==len(b.phases)-d
        counts=Counter(abs(x) for r in b.rows for x in r)
        local_ports=set(range(3**d+1,3**d+1+12*d))
        if d>=2:
            available={u for v,u in enumerate(b.phases,1) if v not in local_ports and counts[v]==2}
            assert available==set(product(range(3),repeat=d))
        print("work affine rank",d,rank,flush=True)
    offsets=tuple(tuple(5*s+(i+s*j)%5 for s in range(3)) for j in range(3) for i in range(5))
    assert rank_mod_three(15,offsets)==len(echelon(
        [[int(c in r) for c in range(15)] for r in offsets],15,3)[1])==13


def closure_rows(k):
    """A subset of actual all-positive flag and pad rows at the two-port element Z0 in each cell."""
    dimension=2*k+1
    T=(1,)+(0,)*(dimension-1)
    zero=(0,)*dimension
    shifts=(zero,T,tuple(-t%3 for t in T))
    b=fixed_block(2)
    counts=Counter(abs(x) for row in b.rows for x in row)
    names={u:v for v,u in enumerate(b.phases,1) if counts[v]==2 and v>9+24}
    assert set(names)==set(product(range(3),repeat=2))
    positive_flags=[r for r in b.rows if all(x>0 and counts[x]==2 and x>9+24 for x in r)]
    assert len(positive_flags)==3
    affine={}
    clauses=[]
    for i in range(k):
        X=tuple(int(j==1+2*i) for j in range(dimension))
        Y=tuple(int(j==2+2*i) for j in range(dimension))
        variables=(X,Y,tuple((-a-b)%3 for a,b in zip(X,Y)))
        def site(s,v):
            key=(i,s,v)
            u,w=b.phases[v-1]
            affine[key]=(u,tuple((t+(w-u)*v)%3 for t,v in zip(shifts[s],variables[s])))
            return key,0
        for s in range(3):
            for r in positive_flags:
                # A diagonal string first gives a fixed displayed phase on sheet zero.
                order=sorted(r,key=lambda v:len(set(b.phases[v-1])))
                assert len(set(b.phases[order[0]-1]))==1
                clauses.append(tuple(site(s,v) for v in order))
        for v in names.values():
            clauses.append(tuple(site(s,v) for s in range(3)))
    return affine,clauses


def test_incumbent(k):
    shores,triples,bits=connected_modules(k)
    r=element_scopes(shores,triples)
    assert all(sum(bits[v] for v in row)==1 for row in r)
    assert rank_mod_three(len(triples),r)==len(triples)-k
    # The actual last Z0 block at the 3rd shore has the L0,R0 port ordering.
    assert all(r[6*k+3*i]==(6*i,6*i+2) for i in range(k))
    dim=2*k+1
    cap=195450*k
    affine,rows=closure_rows(k)
    partial=[]
    for level in (None,0,1,2):
        conditions=[local_condition(r,affine,level) for r in rows]
        found,sizes,trials=factor_parameters(conditions,dim,cap)
        assert sizes==(dim,)
        assert (found is None)==(3**dim>cap)
        if found is not None:
            phases={v:(a+sum(x*y for x,y in zip(vec,found)))%3 for v,(a,vec) in affine.items()}
            assert all(len({phases[v] for v,_ in row})==3 if level is None
                       else any(phases[v]==level for v,_ in row) for row in rows)
        else:
            assert trials==1
        partial.append(trials)
    # Actual site phases of the pinned root and highest numbered free columns.
    # Pick names with constant zero and (0,1) from the observed deficit-three flags.
    root=(0,0)
    names={u:v for v,u in enumerate(fixed_block(2).phases,1) if (0,0,v) in affine}
    upper=[(0,1,names[root])]
    upper += [(i,s,names[(0,1)]) for i in range(k) for s in (0,1)]
    assert len(upper)==dim and all(affine[v][0]==0 for v in upper)
    assert len(echelon([affine[v][1] for v in upper],dim,3)[1])==dim
    # The canonical trial reproduces the unrotated matching in all three sheets.
    for level in range(3):
        assert any(all(affine[v][0]!=level for v,_ in row) for row in rows)
    print("cells",k,"full signed rows",cap,"pinned affine dimension",dim,"trials available",3**dim,
          "induced factored trials by level",partial,flush=True)
    return upper


if __name__=="__main__":
    affine_rank_checks()
    for k in (1,2,5,6,9,20):
        test_incumbent(k)
