"""Score the numbered source and compare all centered pair tests."""
from itertools import product
from random import Random

import numpy as np

from centered_integer_from_arbitrary_projected_charge_rows import center, difference_screen
from check_prescribed_cubic_moments_from_written_matrix_rows import (
    cube,rows_of,small_layout,syndrome,
)
from check_repeated_terms_against_fourteen_total_vectors import change_basis
from check_rigid_groups_using_only_the_maximum_gram_total import compare
from one_decisive_count_from_independent_demand_intervals import acquire_groups, one, read
from shared_integer_from_numbered_cubic_tables import Space
from signed_slack_groups_from_unfiltered_integer_maxima import proposals
from split_order_five_clusters_for_one_weighted_count import Layout
from two_centered_tests_and_a_mixed_charge_with_thirteen_units import Many


def oracle(ids,truth):
    positions = {j:i for i,j in enumerate(ids)}
    signs = np.zeros(len(ids),dtype=np.int64)
    perm = []
    for g,d in truth:
        for j,s in g:
            signs[positions[j]] = 2*s-1
            perm.append(positions[j])
    rev = signs < 0
    def maximum(w):
        w = np.asarray(w,dtype=np.int64)
        z = (w*signs)[perm]
        fixed = int(w[rev].sum())
        start = 0
        for g,d in truth:
            v = np.sort(z[start:start+len(g)])
            fixed += int(v[-60:].sum()+np.maximum(v[60:-60],0).sum())
            start += len(g)
        return fixed
    return maximum


def centered(fields, ids, p, mark, sign):
    # A shared real witness for every centered generator, not just the
    # first rows in elimination order. Test all row combinations at m=1.
    if mark == sign:
        return
    lo,hi = p.word(0,0),p.word(9,1)
    twice = {j:(lo[i]+hi[i] if p.mask[i]<0 else 2-lo[i]-hi[i])
             for i,j in enumerate(ids)}
    for q,rows in fields.items():
        vectors = product(range(q),repeat=len(rows)) if len(rows)<=2 else (
            [int(i==j) for i in range(len(rows))] for j in range(len(rows)))
        count = 0
        for v in vectors:
            coeff = {j:center(sum(t*r.get((j,),0) for t,r in zip(v,rows)),q)
                     for j in ids}
            val = sum(coeff[j]*twice[j] for j in ids)
            assert val%2==0
            assert (val//2+sum(t*r.get((),0) for t,r in zip(v,rows)))%q==0
            count += 1
        if len(rows)==2:
            assert count == q*q


def run(m, sign, extra=0, subset=False):
    p = Many(m,sign,75190+sign+7*m,extra,subset)
    base = p.sizes()
    if m==1:
        assert p.score(sign,p.joint(sign)) == base
        if extra:
            assert p.score(1-sign,p.joint(1-sign)) == base
    layout = Layout(base[-1])
    ids = tuple(layout.place(j-1) for j in p.ids)
    truth = tuple((tuple((ids[i],int(p.mask[i]<0)) for i in g),d)
                  for g,d in zip(p.pools,p.widths))
    log = {}
    found = acquire_groups(ids,oracle(ids,truth),log)
    compare([g for g,d in found],[g for g,d in truth])
    assert all(d==len(g)-120 for g,d in found)
    print('rank, sign, extra, subset, costs, groups',m+1,sign,extra,subset,base,log,
          flush=True)
    for trial in (sign,1-sign):
        fields = {}
        for q,rows in p.numbered(trial,{}).items():
            p.separate(trial,q)
            s = Space(q)
            for r in rows:
                moved = {():sum(r.values())}
                for j,c in r.items():
                    if j:
                        moved[layout.place(j[0]-1),] = -c
                s.add(moved)
            fields[q] = s.on(ids)
            assert len(fields[q]) == m+1
        if not extra:
            centered(fields,ids,p,trial,sign)
        for j in (0,1):
            order = Random(j).sample(ids,len(ids)) if j else ids
            rows = change_basis(fields,j) if j else fields
            prior = list(proposals(rows,order,[g for g,d in found]))
            if subset:
                # After constancy only E+R survives and carries no marker.
                assert len(prior)>0 and m==1
                measured = {ids[i] for g in p.pools[:2] for i in g}
                for w,r in prior:
                    assert all(a==0 for i,a in zip(order,w) if i in measured)
                    x = {i:b ^ int(v>0) for i,b,v in zip(ids,p.word(0,0),p.mask)}
                    t = sum(abs(a) for i,a in zip(order,w) if x[i]==int(a>0))
                    assert all((t-r[q])%q==0 for q in r)
            else:
                assert not prior
            if not extra and not subset:
                assert difference_screen(None,len(order),rows,order)
            for arbitrary in (False,True):
                log = {}
                result = one(rows,order,found,arbitrary=arbitrary,stats=log)
                expect = trial != sign and not extra and (arbitrary or not subset)
                assert bool(result)==expect, (trial,arbitrary,log)
                if result is None:
                    continue
                weights,rhs = result
                f = oracle(order,truth)
                neg = sum(max(0,-a) for a in weights)
                high = neg+f(weights)
                low = neg-f(tuple(-a for a in weights))
                assert high-low == 13
                assert not any(all(u%q==r for q,r in rhs.items())
                               for u in range(low,high+1))
                if not j and arbitrary:
                    print('span, offsets, free, charged, retained, right',
                          (low,high),rhs,log,flush=True)


def mini():
    p,_ = small_layout()
    rows = rows_of(p)
    results = []
    for a,b in product(range(4),range(2)):
        x = np.frombuffer(p.lift(cube(2,a)),dtype=np.uint8).copy()
        x[p.marker] ^= b
        val = read(rows,syndrome(rows,x),p.marker,p.t,{},arbitrary=True)
        assert val == x[p.marker]
        results.append(val)
    print('miniature',len(rows),results)


if __name__ == '__main__':
    costs = [9*abs(center(t,15))+abs(center(4*t,15)) for t in range(1,8)]
    assert costs == [13,25,30,37,50,60,65]
    for sign in range(2):
        run(1,sign)
        run(1,sign,extra=1)
        run(1,sign,subset=True)
        run(5,sign)
    mini()
