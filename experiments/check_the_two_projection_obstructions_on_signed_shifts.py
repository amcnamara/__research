"""Pay all modular links. Compare old lists, earlier bounded coefficients and CRT."""
from math import prod
from random import Random

from centered_integer_from_arbitrary_projected_charge_rows import restrict_five
from check_repeated_terms_against_fourteen_total_vectors import change_basis
from check_two_mixed_charge_columns_and_a_full_support_obstruction import check
from cluster_counts_before_a_common_signed_row import blocks, combine
from mixed_charge_rows_with_both_projection_obstructions import fixture, Mixed
from one_weighted_integer_on_numbered_demand_clusters import acquire as previous
from shared_integer_from_numbered_cubic_tables import Space
from split_order_five_clusters_for_one_weighted_count import Layout


def costs(p):
    """Get exact indexed counts, without expanding the rigid pool ternaries."""
    v = p.start-1
    c = len(p.header)
    for q, t, raw, names, _, start in p.modules():
        c += len(raw)
        v = start-1
    for group in p.pools:
        n = len(group)
        v += 120*(2*n-2)
        c += 120*(4*(n-2)+2+n)+60*59*n
    return v, c, 2*v+7*c


def test(grid, rigid, sign, seed, *, physical):
    p = Mixed(fixture(grid), rigid, sign, seed)
    count = costs(p)
    if physical:
        assert p.score(sign, p.honest()) == count
    layout = Layout(count[-1])
    print('grid, split, sign, physical, size, packets, base, padded', grid, rigid,
          sign, physical, p.n, len(p.packets), count, layout.total_cost(*count), flush=True)
    ids = tuple(layout.place(i-1) for i in p.ids)
    named = tuple(tuple(ids[j] for j in group) for group in p.pools)
    orient = {i: 1 if old < 0 else -1 for i, old in zip(ids, p.mask, strict=True)}
    for trial in (sign, 1-sign):
        fields = {}
        for q, rows in p.numbered(trial, {}).items():
            v = p.witness(trial, q)
            assert all(60 <= sum(v[i] for i in g) <= len(g)-60 for g in p.pools)
            s = Space(q)
            for row in rows:
                moved = {(): sum(row.values())}
                for j, c in row.items():
                    if j:
                        moved[layout.place(j[0]-1),] = -c
                s.add(moved)
            fields[q] = s.on(ids)
        assert {q: len(a) for q, a in fields.items()} == {3: 1+grid+rigid, 5: 1+grid+rigid}
        reduced = restrict_five(fields, ids)
        assert len(reduced[5]) == 1+grid
        # Recover the simultaneous groups checked by the older reader.
        lookup = {ids[j]: i for i, g in enumerate(p.pools) for j in g}
        intervals = {}
        for group in blocks(fields, ids):
            labels = {i for i, b in group}
            components = {lookup[i] for i in labels}
            if min(components) >= p.base:
                assert len(components) == 1 and len(group) == 60
                assert any(labels == {ids[j] for j in half}
                           for g in p.pools[p.base:] for half in (g[:60], g[60:]))
                intervals[group] = range(61)
            else:
                assert max(components) < p.base
                for k in components:
                    assert {ids[j] for j in p.pools[k]} <= labels
                    assert len({(2*b-1)*orient[i] for i, b in group if lookup[i] == k}) == 1
                lo = 60*len(components)
                intervals[group] = range(lo, lo+1+13*int(0 in components))
        assert prod(map(len, intervals.values())) == 14*61**(2*rigid)
        log = {}
        got = combine(fields, ids, intervals.__getitem__, log)
        assert log['cost'] == 14*61**(2*rigid)
        assert got == (trial == sign or log['cost'] > p.n+1)
        for full in (False, True):
            assert previous(fields, ids, full=full, log={}) is None
        pair = check(fields, named, orient, ids, trial, sign)
        assert pair[0][1] == 7 and pair[1][1] == (15 if grid else 7)
        print('trial, sizes, old cost/cap, partial and full', trial,
              (len(fields[3]), len(fields[5]), len(reduced[5])), log['cost'], p.n+1,
              pair, flush=True)
        for j in range(2):
            orders = Random(j).sample(ids, len(ids))
            alt = check(change_basis(fields, j), named, orient, orders, trial, sign)
            assert alt[0][1] == 7 and alt[1][1] == (15 if grid else 7)


if __name__ == '__main__':
    for grid, split in [(False, 1), (True, 1), (True, 0), (True, 8)]:
        for sign in range(2):
            test(grid, split, sign, 197+sign+int(grid), physical=split == 1)
