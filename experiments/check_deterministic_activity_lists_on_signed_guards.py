"""Run the deterministic replacement against the signed input itself."""
from itertools import product

from ordered_activities_from_guard_signatures import representatives
from a_hidden_dense_or_product_test_on_signed_guard_orders import (
    acquire, encode, mixed, more, recover, values)
from recovering_independent_polar_components_from_mixed_rows import (
    recover as blocks)
from charging_affine_tests_in_recovered_polar_pairs import enlarged
from check_a_fixed_prime_host_on_both_public_signs import all_corners
from checking_a_mixed_guard_path_without_translations import odd_center


def expand_all(kind,sign):
    if kind=='paired':
        n,F=enlarged(2,2)
    else:
        n,F=more(1,kind)
    rows,_=encode(n,mixed(n,F,37),sign,14)
    m,H,expand,_,free=acquire(rows)
    assert m==n and not free
    if kind=='paired':
        B,w,R=H,blocks(m,H,4),[]
    else:
        B,w,R=recover(m,H)
        assert len(R)==1
    log=[]
    L=representatives(m,B,w,limit=128,log=log)
    assert L is not None
    hits=[x for x in L if not values(R,x)]
    if kind=='forbidden':
        assert not hits
    else:
        assert hits
    keys={abs(v) for c in rows for v in c}
    for x in hits:
        assert not values(H,x)
        actual=expand(x)
        assert set(actual)==keys
        assert all(any(actual[abs(l)]==int(l>0) for l in c) for c in rows)
    print(kind,sign,len(rows),max(a for a,b in log),len(L),len(hits),hits[:1],
          flush=True)


if __name__=='__main__':
    for k,s in product(('dense','product','forbidden','paired'),range(2)):
        expand_all(k,s)
    all_corners()
    odd_center()
