"""Instantiate the field and real obstructions from the written shift gates.

Large maxima use the proved support formula for the printed banks. The small
raw_values sweep is an independent direct control on the numerical procedure.
"""
from random import Random

import numpy as np

from centered_integer_from_arbitrary_projected_charge_rows import (
    difference_screen, normalized, restrict_five,
)
from check_prescribed_cubic_moments_from_written_matrix_rows import (
    cube, rows_of, small_layout, syndrome,
)
from check_repeated_terms_against_fourteen_total_vectors import change_basis
from check_rigid_groups_using_only_the_maximum_gram_total import compare
from check_the_two_projection_obstructions_on_signed_shifts import costs
from cluster_counts_before_a_common_signed_row import blocks
from crossed_quarters_in_two_hidden_demand_groups import Quarters
from one_weighted_integer_on_numbered_demand_clusters import acquire as old_acquire
from rigid_site_groups_from_changes_of_a_real_total import count, probe_groups, read
from shared_integer_from_numbered_cubic_tables import Space
from signed_directions_in_several_numbered_field_rows import propagate
from split_order_five_clusters_for_one_weighted_count import Layout


def maximum_oracle(ids, pools, orientation):
    """Use the exact maximum of the box and capacity inequalities."""
    index = {name: i for i, name in enumerate(ids)}
    source = [index[name] for pool in pools for name in pool]
    polarity = np.array([orientation[ids[i]] for i in source], dtype=np.int16)
    perm = np.array(source)
    def maximum(w):
        c = np.asarray(w, dtype=np.int16)[perm]
        signed = c * polarity
        fixed = c[polarity < 0].sum()
        rigid = np.sort(signed[133:].reshape((-1, 120)), axis=1)
        slack = np.sort(signed[:133])
        return int(fixed + rigid[:,60:].sum() + slack[73:].sum() +
                   np.maximum(slack[60:73],0).sum())
    return maximum


def pressures(fields, ids):
    log = {}
    assert propagate(fields, ids, log) is None
    assert log['reason'] == 'not in the row space'
    assert not restrict_five(fields, ids)[5]
    assert normalized(fields, ids) is None
    assert difference_screen(None, len(ids), fields, ids)
    for full in (False, True):
        assert old_acquire(fields, ids, full=full, log={}) is None


def replay(pairs, sign, seed):
    p = Quarters(pairs, sign, seed)
    physical = costs(p)
    if pairs == 1:
        assert p.score(sign, p.honest()) == physical
    layout = Layout(physical[-1])
    ids = tuple(layout.place(i-1) for i in p.ids)
    pools = [tuple(ids[i] for i in pool) for pool in p.pools]
    orientation = {j: 1 if u < 0 else -1 for j, u in zip(ids, p.mask, strict=True)}
    maximum = maximum_oracle(ids, pools, orientation)
    # Same real support in the two trials. No field used to find groups.
    stats = {}
    groups = probe_groups(ids, maximum, stats)
    assert stats['slack'] == 133 and stats['calls'] < 6*len(ids)**2
    truth = [tuple((i, int(orientation[i]>0)) for i in pool) for pool in pools[1:]]
    compare(groups, truth)
    print('size, sign, packets, printed, padded, slopes', p.n, sign,
          len(p.packets), physical, layout.total_cost(*physical), stats, flush=True)
    for trial in (sign, 1-sign):
        fields = {}
        for q, rows in p.numbered(trial, {}).items():
            p.separate(trial, q)
            s = Space(q)
            for row in rows:
                moved = {(): sum(row.values())}
                for name, v in row.items():
                    if name:
                        moved[layout.place(name[0]-1),] = -v
                s.add(moved)
            fields[q] = s.on(ids)
            assert len(fields[q]) == pairs+1
        for j in range(4):
            rows = change_basis(fields, j) if j else fields
            order = Random(j).sample(ids, len(ids)) if j else ids
            if not j and trial == sign:
                print('classes 3/5/both', [sorted(map(len, blocks(g, ids))) for g in
                      ({3:rows[3]}, {5:rows[5]}, rows)])
            pressures(rows, order)
            w, r = count(rows, order, groups)
            coeff = dict(zip(order, w, strict=True))
            atom = []
            for pool in pools:
                z, = {coeff[i]*orientation[i] for i in pool}
                atom.append(z)
            assert abs(atom[0]) == 1
            assert atom == [atom[0]]+[atom[0],7*atom[0]]*pairs
            lo = 60*sum(map(abs, atom))
            yes = [v for v in range(lo,lo+14) if all(v%q == r[q] for q in (3,5))]
            endpoint = lo + 13*(sign if atom[0] == 1 else 1-sign)
            assert yes == ([endpoint] if trial == sign else [])
            if not j:
                print('trial, terms, negative copies, residues, accepted', trial,
                      sum(map(abs,w)), sum(max(-a,0) for a in w), r, yes, flush=True)


def mini():
    p, _ = small_layout()
    rows = rows_of(p)
    answers = []
    for u in range(4):
        for flip in range(2):
            a = np.frombuffer(p.lift(cube(2, u)), dtype=np.uint8).copy()
            a[p.marker] ^= flip
            z = read(rows, syndrome(rows, a), p.marker, p.t, {})
            assert z == a[p.marker]
            answers.append(z)
    print('miniature', len(rows), answers)


if __name__ == '__main__':
    for size in (1, 3):
        for k in range(2):
            replay(size, k, 1957+31*size+k)
    mini()
