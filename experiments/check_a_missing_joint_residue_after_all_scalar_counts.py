"""Compare the joint certificate with the full single-row and difference tests."""
from itertools import product
from random import Random

import numpy as np

from centered_integer_from_arbitrary_projected_charge_rows import difference_screen
from check_prescribed_cubic_moments_from_written_matrix_rows import (
    cube,rows_of,small_layout,syndrome,
)
from check_repeated_terms_against_fourteen_total_vectors import change_basis
from check_the_mixed_count_against_all_centered_charge_rows import oracle
from one_decisive_count_from_independent_demand_intervals import acquire_groups, one
from shared_integer_from_numbered_cubic_tables import Space
from shifted_interval_images_in_the_numbered_demand_plane import Plane
from split_order_five_clusters_for_one_weighted_count import Layout
from two_verified_totals_on_independent_token_intervals import family, read, survivors


def projections():
    for d,h in [(2,8),(8,11)]:
        points = [(a+b,a-b+c-h) for a,b,c in product(range(8),range(9),range(d+1))]
        assert not any(x%15==y%15==0 for x,y in points)
        for q in (3,5):
            p = 8-q
            all_q = [(x,y) for x,y in points if x%q==y%q==0]
            counts = [sum((x+j*y)%p==0 for x,y in all_q) for j in range(p)]
            counts.append(sum(y%p==0 for x,y in all_q))
            print('third width, full field, surviving counts',d,q,counts)
            if d==8:
                assert all(counts)
            if d==2 and q==5:
                assert counts==[0,4,2,0]


def all_differences():
    # w has residues (alpha+beta,alpha-beta,beta) on A,B,C.
    cases = []
    for u,v,r in product(range(-7,8),repeat=3):
        if (u-v-2*r)%15:
            continue
        width = 7*abs(u)+8*abs(v)+8*abs(r)
        mid = 7*u+8*v+8*r
        assert (mid-2*11*r)%15==0
        t = mid+15*(mid%2)
        assert t%2==0 and abs(t-mid)<=width
        cases.append(((u,v,r),t,mid))
    for (x,s,a),(y,t,b) in product(cases,repeat=2):
        width = sum(k*abs(i-j) for k,i,j in zip((7,8,8),x,y))
        assert abs((s-t)-(a-b))<=width
    print('centered representatives, differences',len(cases),len(cases)**2)


def run(m,sign):
    p = Plane(m,sign,44201+29*m+sign)
    base = p.sizes()
    if m==1:
        assert p.score(sign,p.joint())==base
    layout = Layout(base[-1])
    ids = tuple(layout.place(j-1) for j in p.ids)
    truth = tuple((tuple((ids[i],int(p.mask[i]<0)) for i in g),d)
                  for g,d in zip(p.pools,p.widths))
    log = {}
    found = acquire_groups(ids,oracle(ids,truth),log)
    assert sorted(d for g,d in found)==sorted(p.widths)
    print('sites, sign, ranks, costs, pivot calls',p.n,sign,m+2,base,log,flush=True)
    for trial in (sign,1-sign):
        fields = {}
        for q,rows in p.numbered(trial,{}).items():
            if sign!=trial:
                p.controls(trial,p.word(0,0,11%q),field_only=q)
            s = Space(q)
            for row in rows:
                new = {():sum(row.values())}
                for j,c in row.items():
                    if j:
                        new[layout.place(j[0]-1),] = -c
                s.add(new)
            fields[q] = s.on(ids)
            assert len(fields[q])==m+2
        for j in (0,1):
            order = Random(j).sample(ids,len(ids)) if j else ids
            rows = change_basis(fields,j) if j else fields
            maximize = oracle(order,truth)
            def values(w):
                return range(-maximize(tuple(-a for a in w)),maximize(w)+1)
            assert one(rows,order,found,arbitrary=True) is None
            assert difference_screen(None,len(order),rows,order,
                                     lambda tables,length,labels,w:values(w))
            passed = [survivors(u,v,values) for u,v in family(rows,order,found)]
            assert len(passed)==1
            tested,minus,plus,both = passed[0]
            if trial==sign:
                assert both
            else:
                assert len(tested)==4 and len(minus)==len(plus)==2 and not both
            if not j:
                print('trial, raw outputs, difference, sum, joint',trial,*passed[0],
                      flush=True)


def mini():
    p,_ = small_layout()
    rows = rows_of(p)
    answers = []
    for a,b in product(range(4),range(2)):
        x = np.frombuffer(p.lift(cube(2,a)),dtype=np.uint8).copy()
        x[p.marker] ^= b
        r = read(rows,syndrome(rows,x),p.marker,p.t,{})
        assert r == x[p.marker]
        answers.append(r)
    print('miniature',len(rows),answers)


if __name__ == '__main__':
    projections()
    all_differences()
    for m,sign in product((1,5),range(2)):
        run(m,sign)
    mini()
