"""Literal lifts, cost-table identities and independent finite tests of the Fano decoder."""

from collections import Counter
from itertools import combinations, product
from random import Random

from fano_ternary_component_decoder import (
    Table, aggregate, contract, decode, half_rounding_loads, orbits, packet_tables,
    round_raw_word, scored_assignment, weighted_heads, weighted_rows,
)
from high_load_fano_ports import (
    PrintedSharing, available_packets, diamond_rows, input_fails, lift, rank,
)
from nonlinear_nae_clause_orbits import scramble
from shared_fano_nae_exteriors import fails, wire_packets
from signed_nae_clause_orbits import Parities


def signed_row(sites, bits):
    return tuple(v * (-1) ** b for v, b in zip(sites, bits))


def weighted_packet_rows(n, clauses):
    banks = available_packets(n)
    joins = []
    for row, weight in clauses:
        if weight == 6:
            groups = [[banks[abs(v)-1].pop() for _ in range(2)] for v in row]
            pairs = [(p, q, i, j) for i, j in combinations(range(3), 2)
                     for p, q in product(groups[i], groups[j])]
        else:
            assert weight == 1
            tips = [banks[abs(row[0])-1].pop() for _ in range(2)]
            b, c = (banks[abs(v)-1].pop() for v in row[1:])
            pairs = [(p, b, 0, 1) for p in tips] + [(p, c, 0, 2) for p in tips] + [(b, c, 1, 2)]
        for p, q, i, j in pairs:
            joins.append((p, q, -1 if (row[i] < 0) == (row[j] < 0) else 1))
    return wire_packets(2*n, joins)


def fano_chain(cells, switched):
    rows = []
    for t in range(cells):
        lines = [tuple(1+7*t+(i+j) % 7 for j in (0, 1, 3)) for i in range(7)]
        if t in switched:
            a, b, c = lines[0]
            lines[0] = (-a, b, c)
        rows.extend(lines)
        if t:
            rows.append((7*t-5, 1+7*t, 7*cells+t))
    return 8*cells-1, rows


def table_checks():
    rng = Random(93746)
    comparisons = 0
    for _ in range(360):
        n = rng.randint(3, 7)
        tables = []
        for _ in range(rng.randint(1, 8)):
            sites = tuple(sorted(rng.sample(range(1, n+1), rng.randint(1, 3))))
            costs = tuple(rng.choice((0, 0, 0, 1, 2, 6)) for _ in orbits(sites))
            tables.append(Table(sites, costs))
        scope, base, rows, weights = weighted_rows(tables)
        optimum = 100
        for bits in product(range(2), repeat=n):
            word = dict(zip(range(1, n+1), bits))
            loss = sum(t.value(word) for t in tables)
            signs = [(-1) ** word[v] for v in scope]
            cost = base + sum(w for row, w in zip(rows, weights)
                              if len({signs[v] * sign for v, sign in row}) == 1)
            assert loss == cost
            optimum = min(optimum, loss)
            comparisons += 1
        roots, residual, escape, _ = contract(tables, range(1, n+1))
        if residual is None:
            assert 0 < escape <= optimum
        else:
            chosen, data = scored_assignment(residual)
            original = {v: chosen.get(r, 0) ^ a for v in range(1, n+1) for r, a in [roots.root(v)]}
            assert data["loss"] == sum(t.value(original) for t in tables)
            assert min(data["lower"], escape if escape is not None else data["lower"]) <= optimum
            assert bool(optimum) or data["lower"] == 0
        _, soft = scored_assignment(aggregate(tables, Parities(range(1,n+1))))
        assert soft["lower"] <= optimum <= soft["loss"] <= optimum + soft["uncovered_weight"]
    return comparisons


def matching_checks():
    rng = Random(89641)
    for _ in range(160):
        n = rng.randint(3, 6)
        rows = [tuple((v, 1) for v in rng.sample(range(n), 3)) for _ in range(rng.randint(1, 8))]
        weights = [rng.randint(1, 8) for _ in rows]
        states = {frozenset(): 0}
        for row, w in zip(rows, weights):
            next_states = states.copy()
            for used, score in states.items():
                for v, _ in row:
                    if v not in used:
                        new = used | {v}
                        next_states[new] = max(next_states.get(new, 0), score+w)
            states = next_states
        heads = weighted_heads(rows, weights)
        assert sum(weights[i] for i in heads.values()) == max(states.values())


def broken_articulation(cells, shore):
    joins = []
    for t in range(cells):
        for i, j in product(range(4), range(shore)):
            joins.append(((4*t, 8+i), (4*t+2, 8+j), 1))
            joins.append(((4*t+1, i), (4*t+3, j), -1))
    model = PrintedSharing(wire_packets(4*cells, joins))
    word, _ = model.complete(dict.fromkeys(model.cores, 0))
    for t in range(cells):
        for v in (2, 3, 4):
            word[137*(4*t+1)+v] = 1
    defaults, changes, paid_neighbors = {}, [], set()
    for i, p in enumerate(model.packets):
        ports = [word[v] for v in p.ports]
        majority = int(sum(ports) >= 2)
        assert not any(p.profile)
        for v, default in p.default.items():
            bit = default ^ majority
            assert v not in defaults or defaults[v] == bit
            defaults[v] = bit
        if len(set(ports)) > 1:
            private = next((v for v in p.outside if len(model.owners[v]) == 1), None)
            if private is not None:
                changes.append(private)
                continue
            for v in p.outside:
                partner = next(j for j in model.owners[v] if j != i)
                if partner not in paid_neighbors:
                    paid_neighbors.add(partner)
                    changes.append(v)
                    break
            else:
                raise AssertionError("three mixed packets must have distinct paying neighbors")
    assert len(changes) == 3*cells
    for v in changes:
        defaults[v] ^= 1
    word.update(defaults)
    result = decode(model)
    assert result["native_loss"] == result["coherent_lower"] == cells*max(0, 3*shore-4)
    assert sum(fails(row, word) for row in model.rows) == 3*cells
    rounded, loss, broken, _ = round_raw_word(model, word)
    assert broken == cells
    assert loss == sum(fails(row, rounded) for row in model.rows) == result["coherent_lower"]
    return 3*len(model.rows)


def native_checks():
    evaluations = 0
    for mask in range(16):
        rows = [signed_row((1, 2, 3), b) for i, b in enumerate(orbits((1, 2, 3))) if mask & (1 << i)]
        model = PrintedSharing(diamond_rows(3, rows))
        for bits in product(range(2), repeat=3):
            assert lift(model, bits)[1] == sum(input_fails(row, bits) for row in rows)
            evaluations += len(model.rows)
        result = decode(model)
        assert result["native_loss"] == result["native_lower"] == (mask == 15)
        assert result["parity_merges"] == (2 if mask.bit_count() == 3 else int(mask.bit_count() == 2))

    model = PrintedSharing(weighted_packet_rows(3, [((1, 2, 3), 6)]))
    orientations = 0
    for bits in product(range(2), repeat=3):
        edges = [(2*i+a, 2*j+b) for i, j in combinations(range(3), 2)
                 for a,b in product(range(2), repeat=2) if bits[i] == bits[j]]
        best = 99
        for payers in product(*edges):
            load = Counter(payers)
            best = min(best, sum(d*(d-1)//2 for d in load.values()))
            orientations += 1
        assert best == lift(model, bits)[1] == 6 * (len(set(bits)) == 1)
        evaluations += len(model.rows)
    assert set(half_rounding_loads(packet_tables(model)).values()) == {6}

    cascade = [(1, 2, 3), (1, 2, -3), (1, -2, 4), (1, 4, 5)]
    model = PrintedSharing(diamond_rows(5, cascade))
    result = decode(model)
    assert result["native_loss"] == result["native_lower"] == result["contracted"]["rows"] == 0
    assert result["parity_merges"] == 2
    evaluations += len(model.rows)

    opposed = [((1, 2, 3), 1), ((1, 2, -3), 1), ((1, -2, 4), 6), ((1, -2, -4), 6)]
    model = PrintedSharing(weighted_packet_rows(4, opposed))
    for bits in product(range(2), repeat=4):
        assert lift(model, bits)[1] == (1 if bits[0] == bits[1] else 6)
        evaluations += len(model.rows)
    result = decode(model)
    assert result["contracted"] is None and result["soft"]["rows"] == 4
    assert result["native_loss"] == result["native_lower"] == 1
    evaluations += len(model.rows)
    for shore, cells in product(range(1, 5), (1, 3)):
        evaluations += broken_articulation(cells, shore)

    for cells, switched in [(1, set()), (2, {0, 1}), (5, {1}), (5, set(range(5)))]:
        n, clauses = fano_chain(cells, switched)
        literal = diamond_rows(n, clauses)
        # Relabel, switch variables, reorder literals and independently complement rows.
        model = PrintedSharing(scramble(literal, 4053+len(switched)))
        result = decode(model)
        assert result["native_loss"] == result["native_lower"] == cells - len(switched)
        assert result["soft"]["uncovered_weight"] == result["rounding_excess_twice"] == 0
        assert result["native_loss"] == sum(fails(row, result["word"]) for row in model.rows)
        ids = range(len(model.joins))
        class_rank = rank([(j.u, j.v) for j in model.joins], ids, False)
        packet_rank = rank([(j.left, j.right) for j in model.joins], ids, True)
        assert len(model.joins) == class_rank + packet_rank + 1
        evaluations += len(model.rows)

    n, rows = fano_chain(1, {0})
    bits = tuple(int(i in (1, 2, 4)) for i in range(1, 8))
    assert not any(input_fails(r, bits) for r in rows)
    missed = (3, 5, 6)
    assert input_fails(missed, bits) and tuple(sorted(missed)) not in {tuple(sorted(map(abs,r))) for r in rows}
    model = PrintedSharing(weighted_packet_rows(n, [(r, 1) for r in rows] + [(missed, 6)]))
    planted, cost = lift(model, bits)
    assert cost == 6
    result = decode(model)
    assert result["soft"]["uncovered_weight"] == 1
    assert result["native_loss"] == sum(fails(row, result["word"]) for row in model.rows)
    groups = {v: [] for t in packet_tables(model) for v in t.sites}
    for v in model.dsu.parent:
        root, _ = model.dsu.root(v)
        if root in groups:
            groups[root].append(v)
    assert len(groups) == 7 and all(len(sites) == 7 for sites in groups.values())
    for mask in range(1, 128):
        damaged = planted.copy()
        for i, sites in enumerate(groups.values()):
            if mask & (1 << i):
                damaged[min(sites)] ^= 1
        rounded, loss, broken, excess = round_raw_word(model, damaged)
        assert broken == mask.bit_count()
        assert loss == sum(fails(row, rounded) for row in model.rows)
        original = sum(fails(row, damaged) for row in model.rows)
        assert 2*(loss-original) <= excess
    return evaluations + (2+2*127)*len(model.rows), orientations


if __name__ == "__main__":
    comparisons = table_checks()
    matching_checks()
    evaluations, orientations = native_checks()
    print(f"{comparisons} exact assignment costs, 160 exhaustive weighted matchings, all 16 zero sets.")
    print(f"{orientations} octahedral orientations, {evaluations} original row checks, two successive parity merges.")
    print("Connected switched Fano chains have certified native optima 1, 0, 4, 0. One omitted row costs six.")
    print("Conditional-expectation rounding verified on each of the 127 nonempty sets of broken port classes.")
    print("Paired K4,s components give native optimum 3 versus coherent optimum 8 per fully shared cell.")
