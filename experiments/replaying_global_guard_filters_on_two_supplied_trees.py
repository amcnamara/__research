"""The received chart is fixed before selecting an evaluation tree."""
from guard_witness_lists_on_a_tree_of_permission_cuts import tree_filters, suffix_tree
from sampling_a_character_threshold_across_a_branching_cut import balanced
from testing_global_quadratics_on_locally_ordered_signed_components import (
    example, recover, values, mixed, acquire, encode)
from check_a_fixed_prime_host_on_both_public_signs import all_corners
from checking_a_mixed_guard_path_without_translations import odd_center


def run(n,F):
    keep,_,Q,W=recover(n,F)
    result=[]
    for T in [suffix_tree(n),balanced(tuple(range(n)))]:
        log=[]
        status,x=tree_filters(n,keep,W,Q,T,128,log)
        if status=='verified':
            assert not values(F,x)
        else:
            assert status=='empty' and x is None
        result.append((x,max(z[1] for z in log),max(z[2] for z in log)))
    assert (result[0][0] is None)==(result[1][0] is None)
    return result


def signed(kind,sign):
    n,F=example(2,kind)
    clauses,_=encode(n,mixed(n,F,37),sign,14)
    m,H,expand,_,free=acquire(clauses)
    assert m==n and not free
    readings=run(m,H)
    for x,_,_ in readings:
        if kind=='forbidden':
            assert x is None
        else:
            a=expand(x)
            assert all(any(a[abs(v)]==int(v>0) for v in c) for c in clauses)
    print('signed',kind,sign,len(clauses),readings,flush=True)


if __name__=='__main__':
    for t in (4,5,6):
        n,F=example(t,'shared')
        print('shared',n,run(n,F),flush=True)
    for sign in (0,1):
        for kind in ('product','dense','forbidden'):
            signed(kind,sign)
    all_corners()
    odd_center()
