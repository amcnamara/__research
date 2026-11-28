"""Recover and score a native word on the printed three-class Fano chain."""

import argparse
import json
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path

from high_load_fano_ports import PrintedSharing, graph_components
from selecting_opposite_pairs_by_clause_matching import extend_heads, positive_cycle
from shared_fano_nae_exteriors import fails, minimum_orientation
from signed_nae_clause_orbits import Parities


def orbits(sites):
    return [(0,) + tail for tail in product(range(2), repeat=len(sites) - 1)]


@dataclass(frozen=True)
class Table:
    sites: tuple
    costs: tuple

    def value(self, word):
        first = word[self.sites[0]]
        index = 0
        for site in self.sites[1:]:
            index = 2 * index + (first ^ word[site])
        return self.costs[index]


def packet_tables(model):
    labels = graph_components([(j.left, j.right) for j in model.joins])
    groups = defaultdict(list)
    for join in model.joins:
        groups[labels[join.left]].append(join)
    tables = []
    for joins in groups.values():
        sites = tuple(sorted({v for j in joins for v in (j.u, j.v)}))
        if len(sites) > 3:
            raise ValueError("a packet component touches more than three independent core classes")
        costs = []
        for bits in orbits(sites):
            word = dict(zip(sites, bits))
            conflicts = [(j.left, j.right) for j in joins if word[j.u] ^ word[j.v] != j.parity]
            costs.append(minimum_orientation(conflicts)[1])
        tables.append(Table(sites, tuple(costs)))
    return tables


def aggregate(tables, parities):
    """Restrict to the current signed equalities and sum tables with coincident scopes."""
    totals = {}
    for table in tables:
        images = {v: parities.root(v) for v in table.sites}
        sites = tuple(sorted({root for root, _ in images.values()}))
        costs = totals.setdefault(sites, [0] * (1 << (len(sites) - 1)))
        for i, bits in enumerate(orbits(sites)):
            root_bits = dict(zip(sites, bits))
            word = {v: root_bits[root] ^ shift for v, (root, shift) in images.items()}
            costs[i] += table.value(word)
    return [Table(sites, tuple(costs)) for sites, costs in sorted(totals.items())]


def forced_pair(table):
    zeros = [bits for bits, cost in zip(orbits(table.sites), table.costs) if cost == 0]
    for i, j in combinations(range(len(table.sites)), 2):
        values = {bits[i] ^ bits[j] for bits in zeros}
        if len(values) == 1:
            return table.sites[i], table.sites[j], values.pop()
    return None


def contract(tables, cores):
    parities = Parities(cores)
    escape = None
    merges = 0
    while True:
        grouped = aggregate(tables, parities)
        inconsistent = [min(t.costs) for t in grouped if min(t.costs) > 0]
        if inconsistent:
            lower = max(inconsistent)
            return parities, None, min(escape, lower) if escape is not None else lower, merges
        for table in grouped:
            pair = forced_pair(table)
            if pair is None:
                continue
            a, b, shift = pair
            assert parities.oppose(a, b if shift else -b)
            price = min(cost for cost in table.costs if cost)
            escape = price if escape is None else min(escape, price)
            merges += 1
            break
        else:
            return parities, grouped, escape, merges


def weighted_rows(tables):
    """Each nonminimum orbit contributes just its excess on its own signed NAE row."""
    sites = sorted({v for t in tables for v in t.sites})
    index = {v: i for i, v in enumerate(sites)}
    rows, costs = [], []
    base = 0
    for table in tables:
        floor = min(table.costs)
        base += floor
        for bits, cost in zip(orbits(table.sites), table.costs):
            if cost > floor:
                rows.append(tuple((index[v], (-1) ** b) for v, b in zip(table.sites, bits)))
                costs.append(cost - floor)
    return sites, base, rows, costs


def weighted_heads(rows, costs):
    """Greedy independence for the transversal matroid, using iterative augmenting paths."""
    heads, pivot = {}, {}
    for start in sorted(range(len(rows)), key=lambda i: (-costs[i], i)):
        queue = deque([start])
        parent = {}
        free = None
        while queue and free is None:
            row = queue.popleft()
            for v, _ in rows[row]:
                if v in parent:
                    continue
                parent[v] = row
                if v not in heads:
                    free = v
                    break
                queue.append(heads[v])
        while free is not None:
            row = parent[free]
            previous = pivot.get(row)
            heads[free], pivot[row] = row, free
            free = previous
    return heads


def scored_assignment(tables):
    sites, base, rows, costs = weighted_rows(tables)
    heads = weighted_heads(rows, costs)
    unknown = set()

    def test_cycle(arcs, group):
        # Outdegree at most two. Enumeration up to this logarithmic cap is polynomial.
        if len(group) <= 8 + len(sites).bit_length():
            return positive_cycle(arcs, group)
        for i in sorted(group):
            for j, sign in arcs[i]:
                if (i, sign) in arcs[j]:
                    return [(i, j, sign), (j, i, sign)]
        # Releasing one cheapest row still certifies the displayed upper cost.
        unknown.update(heads[i] for i in group)
        return None

    released, _, roots = extend_heads(rows, costs, len(sites), heads, test_cycle)
    bits = {site: int(roots[i][1] < 0) for i, site in enumerate(sites)}
    loss = sum(t.value(bits) for t in tables)
    covered = set(heads.values())
    omitted = sum(w for i, w in enumerate(costs) if i not in covered)
    lower = base + sum(costs[i] for i in released - unknown)
    assert lower <= loss <= base + sum(costs[i] for i in released) + omitted
    return bits, {"loss": loss, "lower": lower, "baseline": base, "rows": len(rows),
                  "uncovered_weight": omitted, "uncertified_terminal_rows": len(unknown)}


def half_rounding_loads(tables):
    """Twice the worst expected cost of making this class fair, summed over its components."""
    loads = Counter()
    for t in tables:
        for v in t.sites:
            other = [u for u in t.sites if u != v]
            load = 0
            for bits in product(range(2), repeat=len(other)):
                fixed = dict(zip(other, bits))
                cost = sum(t.value(fixed | {v: b}) for b in range(2))
                load = max(load, cost)
            loads[v] += load
    return loads


def common_rounding_loads(tables):
    """Return twice the common fair-bit budget and the integer best-response budget per class."""
    incident = defaultdict(list)
    for table in tables:
        for v in table.sites:
            incident[v].append(table)
    fair_twice, best_response = {}, {}
    for v, group in incident.items():
        neighbors = sorted({u for table in group for u in table.sites if u != v})
        fair, best = 0, 0
        for bits in product(range(2), repeat=len(neighbors)):
            fixed = dict(zip(neighbors, bits))
            costs = []
            for b in range(2):
                fixed[v] = b
                costs.append(sum(table.value(fixed) for table in group))
            fair = max(fair, sum(costs))
            best = max(best, min(costs))
        fair_twice[v], best_response[v] = fair, best
    return fair_twice, best_response


def intact_classes(model, word, tables):
    sites = {v for t in tables for v in t.sites}
    observed = {v: set() for v in sites}
    for v in model.dsu.parent:
        root, offset = model.dsu.root(v)
        if root in observed:
            observed[root].add(word[v] ^ offset)
    fixed = {r: next(iter(values)) for r, values in observed.items() if len(values) == 1}
    return fixed, sorted(sites - fixed.keys())


def round_raw_word(model, word):
    """Round broken participating classes by conditional expectations and price the lift."""
    tables = packet_tables(model)
    fixed, inconsistent = intact_classes(model, word, tables)

    def expected_eighths(table):
        free = [v for v in table.sites if v not in fixed]
        total = sum(table.value(fixed | dict(zip(free, bits))) for bits in product(range(2), repeat=len(free)))
        return total * (8 >> len(free))

    for v in inconsistent:
        affected = [t for t in tables if v in t.sites]
        scores = []
        for bit in range(2):
            fixed[v] = bit
            scores.append(sum(expected_eighths(t) for t in affected))
        fixed[v] = int(scores[1] < scores[0])
    rounded, loss = model.complete(fixed)
    original = sum(fails(row, word) for row in model.rows)
    loads = half_rounding_loads(tables)
    excess_twice = sum(max(0, loads[v]-6) for v in inconsistent)
    assert 2 * (loss - original) <= excess_twice
    return rounded, loss, len(inconsistent), excess_twice


def round_by_last_class(model, word):
    """Repair a broken class by minimizing the costs that just became fully determined."""
    tables = packet_tables(model)
    fixed, inconsistent = intact_classes(model, word, tables)
    position = {v: i for i, v in enumerate(inconsistent)}
    charged = defaultdict(list)
    for table in tables:
        broken = [v for v in table.sites if v in position]
        if broken:
            charged[max(broken, key=position.get)].append(table)
    excess_twice = 0
    for v in inconsistent:
        scores = []
        for bit in range(2):
            fixed[v] = bit
            scores.append(sum(t.value(fixed) for t in charged[v]))
        fixed[v] = int(scores[1] < scores[0])
        excess_twice += 2 * max(0, min(scores) - 3)
    rounded, loss = model.complete(fixed)
    original = sum(fails(row, word) for row in model.rows)
    assert 2 * (loss - original) <= excess_twice
    return rounded, loss, len(inconsistent), excess_twice


def decode(model):
    tables = packet_tables(model)
    identity = Parities(model.cores)
    bits, soft = scored_assignment(aggregate(tables, identity))
    parities, residual, escape, merges = contract(tables, model.cores)
    hard = None
    if residual is None:
        hard_lower = escape
    else:
        roots, hard = scored_assignment(residual)
        hard_lower = hard["lower"] if escape is None else min(escape, hard["lower"])
        if hard["loss"] <= soft["loss"]:
            bits = {v: roots.get(r, 0) ^ a for v in model.cores for r, a in [parities.root(v)]}
    coherent_lower = max(soft["lower"], hard_lower)
    word, loss = model.complete(bits)
    assert loss == min(soft["loss"], hard["loss"] if hard is not None else soft["loss"])
    excess_twice = sum(max(0, load - 6) for load in half_rounding_loads(tables).values())
    _, budgets = common_rounding_loads(tables)
    conditional_excess = sum(max(0, v-3) for v in budgets.values())
    native_lower = max(min(3, coherent_lower), coherent_lower - conditional_excess)
    assert 0 <= native_lower <= coherent_lower <= loss
    return {"word": word, "native_loss": loss, "coherent_lower": coherent_lower,
            "native_lower": native_lower, "parity_merges": merges, "face_escape_cost": escape,
            "rounding_excess_twice": excess_twice, "conditional_rounding_excess": conditional_excess,
            "soft": soft, "contracted": hard}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path, help="JSON array of signed printed NAE triples")
    args = parser.parse_args()
    print(json.dumps(decode(PrintedSharing(json.loads(args.rows.read_text())))))
