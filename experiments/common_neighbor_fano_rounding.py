"""Conditional repair on the eight-diamond cells and its four-versus-three limit."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from fano_ternary_component_decoder import (
    Table, common_rounding_loads, decode, half_rounding_loads, orbits, packet_tables, round_by_last_class,
)
from high_load_fano_ports import PrintedSharing, diamond_rows, input_fails, lift
from nonlinear_nae_clause_orbits import scramble
from shared_fano_nae_exteriors import fails, wire_packets


def packet_usage(rows):
    counts = Counter()
    for a, b, c in rows:
        counts.update((abs(a), abs(a), abs(b), abs(c)))
    return counts


def triangle_control():
    # The first literal receives two packets in the native diamond.
    rows = [(2,3,1), (2,3,1), (3,2,1), (3,4,1), (4,3,1), (4,3,1),
            (-2,4,1), (4,-2,1)]
    assert set(packet_usage(rows).values()) == {8}
    model = PrintedSharing(diamond_rows(4, rows))
    tables = packet_tables(model)
    u = model.dsu.root(9)[0]
    separate = half_rounding_loads(tables)
    fair, best = common_rounding_loads(tables)
    assert (separate[u], fair[u], best[u]) == (8, 6, 2)
    assert max(fair.values()) <= 6
    literal = 0
    costs = []
    for bits in product(range(2), repeat=4):
        word, cost = lift(model, bits)
        assert cost == sum(input_fails(r, bits) for r in rows) == sum(fails(r, word) for r in model.rows)
        literal += len(model.rows)
        costs.append(cost)
    assert min(costs) == 0 and len(model.rows) == 1824
    return literal


def positive_cycle(k):
    rows = []
    for j in range(k):
        u, a, b, c = (4*j+i for i in (1,2,3,4))
        next_b = 4*((j+1) % k)+3
        for tip, other in ((a,b), (c,b), (c,a)):
            rows.extend(((tip,other,u), (tip,other,-u)))
        rows.extend(((next_b,a,u), (next_b,a,u)))
    assert set(packet_usage(rows).values()) == {8}
    return rows


def round_damaged(model, base, masks):
    tables = packet_tables(model)
    _, limits = common_rounding_loads(tables)
    members = defaultdict(list)
    for site in model.dsu.parent:
        r, _ = model.dsu.root(site)
        if r in limits:
            members[r].append(site)
    groups = sorted(members)
    checks = 0
    for mask in masks:
        damaged = base.copy()
        selected = [v for i, v in enumerate(groups) if (mask >> i) & 1]
        for v in selected:
            damaged[min(members[v])] ^= 1
        corrected, loss, breaks, excess = round_by_last_class(model, damaged)
        before = sum(fails(row, damaged) for row in model.rows)
        assert breaks == len(selected)
        assert 2*(loss-before) <= excess <= 2*sum(max(0, limits[v]-3) for v in selected)
        assert sum(fails(row, corrected) for row in model.rows) == loss
        checks += 2*len(model.rows)
    return checks


def cycle_controls():
    literal = 0
    for k in (2, 3, 5):
        rows = positive_cycle(k)
        model = PrintedSharing(diamond_rows(4*k, rows))
        base, cost = lift(model, (0,0,1,0)*k)
        tables = packet_tables(model)
        fair, best = common_rounding_loads(tables)
        hubs = {model.dsu.root(137*8*j+9)[0] for j in range(k)}
        assert set(fair) == set(best) and {v for v in fair if fair[v] > 6} == hubs
        assert all((fair[v], best[v]) == (8,3) for v in hubs) and max(best.values()) == 3
        assert len(model.rows) == 1824*k and cost == k
        literal += len(model.rows)
        if k == 2:
            for bits in product(range(2), repeat=8):
                word, loss = lift(model, bits)
                assert loss == sum(input_fails(row, bits) for row in rows) >= k
                assert loss == sum(fails(row, word) for row in model.rows)
                literal += len(model.rows)
        # Reconstructing the scopes and budgets from relabeled signed rows requires no planted roles.
        switched = PrintedSharing(scramble(model.rows, 19+k))
        f, m = common_rounding_loads(packet_tables(switched))
        assert sorted(f.values()) == sorted(fair.values()) and sorted(m.values()) == sorted(best.values())
        result = decode(switched)
        assert result['conditional_rounding_excess'] == 0
        assert result['native_lower'] == result['coherent_lower'] <= k <= result['native_loss']
        masks = range(1, 32) if k == 2 else [1, 7, (1 << (4*k))-1]
        literal += round_damaged(model, base, masks)
    return literal


def missing_edge_cells(cells):
    joins = []
    for t in range(cells):
        for i, j in product(range(4), range(3)):
            if (i,j) == (0,0):
                continue
            joins.extend((((4*t,8+i),(4*t+2,8+j),1), ((4*t+1,i),(4*t+3,j),-1)))
    model = PrintedSharing(wire_packets(4*cells, joins))
    tables = packet_tables(model)
    _, budgets = common_rounding_loads(tables)
    assert sorted(budgets.values()) == [4]*(2*cells)
    assert all(sorted(table.costs) == [0,4] for table in tables)
    word, coherent = model.complete(dict.fromkeys(model.cores, 0))
    assert coherent == 4*cells
    for j in range(cells):
        for v in (2,3,4):
            word[137*(4*j+1)+v] = 1
    values, repair = {}, []
    for p in model.packets:
        assert not any(p.profile)
        ports = [word[v] for v in p.ports]
        majority = int(sum(ports) >= 2)
        for v, normal in p.default.items():
            after = normal ^ majority
            assert v not in values or values[v] == after
            values[v] = after
        if len(set(ports)) > 1:
            repair.append(next(v for v in p.outside if len(model.owners[v]) == 1))
    assert len(repair) == 3*cells
    for v in repair:
        values[v] ^= 1
    word.update(values)
    assert sum(fails(r, word) for r in model.rows) == 3*cells
    selected, cost, broken, excess = round_by_last_class(model, word)
    assert (cost,broken,excess) == (4*cells,cells,2*cells)
    assert sum(fails(r, selected) for r in model.rows) == cost
    return 3*len(model.rows)


def budget_checks():
    rng = Random(6393)
    count = 0
    for _ in range(40):
        n = rng.randrange(3, 7)
        ts = []
        for _ in range(rng.randrange(3, 11)):
            sites = tuple(sorted(rng.sample(range(n), rng.randint(1, 3))))
            ts.append(Table(sites, tuple(rng.randrange(7) for _ in orbits(sites))))
        fair, best = common_rounding_loads(ts)
        independent = half_rounding_loads(ts)
        order = list(range(n))
        rng.shuffle(order)
        for i in fair:
            assert 2*best[i] <= fair[i] <= independent[i]
        for mask in range(1, 1 << n):
            broken = [v for v in order if (mask >> v) & 1]
            fixed = {v: rng.randrange(2) for v in order if v not in broken}
            target = [t for t in ts if set(t.sites).intersection(broken)]
            total = 0
            for v in broken:
                ready = [t for t in target if v in t.sites and all(u == v or u in fixed for u in t.sites)]
                candidates = [sum(t.value(fixed | {v: b}) for t in ready) for b in range(2)]
                fixed[v] = int(candidates[1] < candidates[0])
                total += min(candidates)
            assert total == sum(t.value(fixed) for t in target) <= sum(best.get(v, 0) for v in broken)
            count += 1
    return count


if __name__ == '__main__':
    print(f'Checked {budget_checks()} partial table repairs with different class orders.')
    print(f'Checked {triangle_control():,} printed rows for the signed 3,3,2 triangle.')
    print(f'Checked {cycle_controls():,} printed rows for the connected positive-minimum cycles.')
    print(f'Checked {sum(missing_edge_cells(k) for k in (1,3)):,} rows in the sharp four-versus-three cells.')
