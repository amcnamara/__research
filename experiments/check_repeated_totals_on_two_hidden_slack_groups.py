"""Test both field ranks, orientation recovery and the literal ternaries."""
from itertools import product
from random import Random

import numpy as np

from centered_integer_from_arbitrary_projected_charge_rows import normalized
from check_prescribed_cubic_moments_from_written_matrix_rows import (
    cube, rows_of, small_layout, syndrome,
)
from check_repeated_terms_against_fourteen_total_vectors import change_basis
from check_rigid_groups_using_only_the_maximum_gram_total import compare
from cluster_counts_before_a_common_signed_row import blocks
from shared_integer_from_numbered_cubic_tables import Space
from signed_directions_in_several_numbered_field_rows import propagate
from signed_slack_groups_from_unfiltered_integer_maxima import probe, proposals, read
from signs_and_capacities_from_overlapping_token_lists import align
from split_order_five_clusters_for_one_weighted_count import Layout
from weighted_demands_with_no_equal_projected_columns import POINTS, Slack


def local():
    for size, q in product((6,8), (3,5)):
        space = Space(q)
        by_count = {}
        for bits in product((0,1),repeat=size):
            if any(sum(a*b for a,b in zip(bits,row)) % q
                   for row in zip(*POINTS[:size])):
                continue
            base = by_count.setdefault(sum(bits), bits)
            space.add({(i,):a-b for i,(a,b) in enumerate(zip(bits,base))})
        assert {2,3,4} <= set(by_count)
        assert len(space.rows) == size-3
        print('block, q, same-weight rank', size, q, len(space.rows))


def run(scale, sign):
    p = Slack(scale, sign, 1000+sign)
    physical = p.sizes()
    if scale == 1:
        assert p.score(sign, p.honest()) == physical
    layout = Layout(physical[-1])
    ids = tuple(layout.place(i-1) for i in p.ids)
    polarities = tuple(int(v<0) for v in p.mask)
    signed = tuple(tuple((ids[i],polarities[i]) for i in pool) for pool in p.pools)
    # Each complete token row or its complement has the same signed component.
    host = [tuple((i,polarities[i] ^ x) for i in g) for g in p.pools for x in (0,1)]
    islands = align(p.n, host)
    assert sorted(map(len,islands)) == [2*p.k+1,2*p.k+6]
    def maximum(w):
        z = sum(a for a,b in zip(w,polarities) if not b)
        for pool in p.pools:
            c = sorted((w[i]*(2*polarities[i]-1) for i in pool),reverse=True)
            z += sum(c[:p.k])+sum(max(v,0) for v in c[p.k:-p.k])
        return z
    log = {}
    groups = probe(ids, maximum, log)
    compare(groups, signed)
    print('sites, sign, packets, indexing, scalar probes', p.n, sign, len(p.packets),
          physical, layout.total_cost(*physical), log, flush=True)
    for b in (0,1):
        fields = {}
        for q, rows in p.numbered(b, {}).items():
            x = p.separate(b, q)
            assert all(p.k <= sum(x[i] for i in pool) <= len(pool)-p.k
                       for pool in p.pools)
            s = Space(q)
            for row in rows:
                moved = {():sum(row.values())}
                for name, value in row.items():
                    if name:
                        moved[layout.place(name[0]-1),] = -value
                s.add(moved)
            fields[q] = s.on(ids)
            assert len(fields[q]) == 60*scale+3
            assert len(blocks({q:fields[q]}, ids)) == p.n
        for j in (0,1,2):
            rows = change_basis(fields, j) if j else fields
            order = Random(j).sample(ids, p.n) if j else ids
            log = {}
            assert propagate(rows, order, log) is None and log['reason']=='disconnected'
            assert normalized(rows, order) is None
            accepted = []
            for w,r in proposals(rows, order, groups):
                coeff = dict(zip(order,w))
                (a,), (c,) = [tuple({coeff[i]*(2*s-1) for i,s in g}) for g in signed]
                if abs(a) != 1:
                    continue
                assert c == 7*a
                lo = p.k*8
                answer = [u for u in range(lo,lo+14) if all(u%q==r[q] for q in r)]
                assert answer == ([lo+13*(sign ^ int(a<0))] if sign==b else [])
                accepted.append((a,c,r,answer))
            assert accepted
            if not j:
                print('trial, rank, signed terms, residues, accepted', b,
                      len(fields[3]), accepted, flush=True)


def mini():
    p, _ = small_layout()
    rows = rows_of(p)
    answers = []
    for u, flip in product(range(4), range(2)):
        a = np.frombuffer(p.lift(cube(2,u)), dtype=np.uint8).copy()
        a[p.marker] ^= flip
        z = read(rows, syndrome(rows,a), p.marker,p.t,{})
        assert z == a[p.marker]
        answers.append(z)
    print('miniature', len(rows), answers)


if __name__ == '__main__':
    local()
    for size, sign in product((1,2), (0,1)):
        run(size, sign)
    mini()
