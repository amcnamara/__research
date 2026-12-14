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


def three_tests(t):
    # Input of c1760f8f5::adverse. The recovery routine sees neither mask.
    from checking_partner_masks_and_nonlocal_affine_tails import one, multiply, polar, candidates
    from removing_a_global_quadratic_before_local_guard_recovery import recover as raw
    n=6*t+1
    M={8<<(6*j) for j in range(1,t)}
    q=multiply({2},M)^{64}
    F=[f for j in range(t) for f in one(j)]
    F[0]=multiply({2},{1}|M)
    F[1]^=q
    F+=[multiply({0,2},{1<<(n-1)}|M),q]
    original=2|(1<<(len(F)-1))
    assert all(m!=original for m,_,_ in candidates(n,[polar(f) for f in F],[]))
    log=[]
    K,_,Q,W=raw(n,F,bound=2,log=log)
    assert len(Q)==3 and log[0][4]==original|1|(1<<(len(F)-2))
    for T in [suffix_tree(n),balanced(tuple(range(n)))]:
        stats=[]
        state,x=tree_filters(n,K,W,Q,T,128,stats)
        assert state=='verified' and x==2 and not values(F,x)
        print('three tests',n,x,max(z[1] for z in stats),max(z[2] for z in stats),flush=True)


if __name__=='__main__':
    for t in (4,7):
        three_tests(t)
    for t in (4,5,6):
        n,F=example(t,'shared')
        print('shared',n,run(n,F),flush=True)
    for sign in (0,1):
        for kind in ('product','dense','forbidden'):
            signed(kind,sign)
    all_corners()
    odd_center()
