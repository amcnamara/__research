"""Recover port assignments from shared Fano rows and test their native loss."""

import argparse
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

from shared_fano_nae_exteriors import fails, fill_body, minimum_orientation, quotient_body, recognize, wire_packets
from signed_nae_clause_orbits import Parities


@dataclass(frozen=True)
class Join:
    site: int
    left: int
    right: int
    u: int
    v: int
    parity: int


class PrintedSharing:
    def __init__(self, rows):
        self.rows = rows
        self.packets, body = recognize(rows)
        self.body, self.dsu, self.degree, self.cores = quotient_body(self.packets, body)
        self.roots = [self.dsu.root(p.ports[0]) for p in self.packets]
        self.owners = defaultdict(list)
        for i, packet in enumerate(self.packets):
            for site in packet.outside:
                self.owners[site].append(i)
        self.joins = []
        for site, ends in self.owners.items():
            if len(ends) == 1:
                continue
            i, j = ends
            u, a = self.roots[i]
            v, b = self.roots[j]
            assert u in self.cores and v in self.cores
            parity = a ^ b ^ self.packets[i].default[site] ^ self.packets[j].default[site]
            self.joins.append(Join(site, i, j, u, v, parity))

    def complete(self, cores):
        filled = fill_body(self.body, self.degree, cores)
        word = {v: filled[r] ^ shift for v in self.dsu.parent for r, shift in [self.dsu.root(v)]}
        defaults = [{v: b ^ filled[r] ^ shift for v, b in p.default.items()}
                    for p, (r, shift) in zip(self.packets, self.roots)]
        conflicts = [j for j in self.joins if (filled[j.u] ^ filled[j.v]) != j.parity]
        payers, loss = minimum_orientation([(j.left, j.right) for j in conflicts])
        word.update({v: defaults[hosts[0]][v] for v, hosts in self.owners.items()})
        for j, payer in zip(conflicts, payers):
            word[j.site] = defaults[j.right if payer == j.left else j.left][j.site]
        assert sum(fails(row, word) for row in self.rows) == loss
        return word, loss


def graph_components(edges):
    neighbors = defaultdict(set)
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    labels = {}
    for start in neighbors:
        if start in labels:
            continue
        labels[start] = start
        todo = [start]
        while todo:
            for other in neighbors[todo.pop()]:
                if other not in labels:
                    labels[other] = start
                    todo.append(other)
    return labels


def rank(pairs, indices, pseudoforest):
    edges = [pairs[i] for i in indices]
    component = graph_components(edges)
    vertices = Counter(component.values())
    if not pseudoforest:
        return len(component)-len(vertices)
    sizes = Counter(component[u] for u, _ in edges)
    return sum(min(size, vertices[root]) for root, size in sizes.items())


def forest_partition(classes, packets):
    """Shortest exchange paths for the two matroids, or a violated rank inequality."""
    pairs = (classes, packets)
    groups = [set(), set()]
    def fits(group, ids):
        return rank(pairs[group], ids, group == 1) == len(ids)
    for new in range(len(classes)):
        parent = {new: None}
        queue = deque([new])
        terminal = None
        while queue and terminal is None:
            i = queue.popleft()
            for g, current in enumerate(groups):
                if i in current:
                    continue
                trial = current | {i}
                if fits(g, trial):
                    terminal = (i, g)
                    break
                for displaced in sorted(current-parent.keys()):
                    if fits(g, trial-{displaced}):
                        parent[displaced] = (i, g)
                        queue.append(displaced)
        if terminal is None:
            witness = set(parent)
            assert len(witness) > rank(classes, witness, False)+rank(packets, witness, True)
            return None, witness
        moves = []
        while terminal is not None:
            i, g = terminal
            moves.append((i, g))
            terminal = parent[i]
        for current in groups:
            current.difference_update(i for i, _ in moves)
        for i, g in moves:
            groups[g].add(i)
        assert all(fits(g, ids) for g, ids in enumerate(groups))
    return groups, None


def projected(j, relations):
    u, a = relations.root(j.u)
    v, b = relations.root(j.v)
    return Join(j.site, j.left, j.right, u, v, j.parity ^ a ^ b)


def solve(model):
    """Perfect-word constructor: exact for one/two-class packet components."""
    relations = Parities(model.cores)
    labels = graph_components([(j.left, j.right) for j in model.joins])
    by_component = defaultdict(list)
    for j in model.joins:
        by_component[labels[j.left]].append(j)
    pending = list(by_component.values())
    while True:
        rest = []
        for joins in pending:
            local = [projected(j, relations) for j in joins]
            roots = sorted({v for j in local for v in (j.u, j.v)})
            if len(roots) > 2:
                rest.append(joins)
                continue
            viable = []
            for bit in range(len(roots)):
                values = {r: bit*int(i > 0) for i, r in enumerate(roots)}
                bad = [(j.left, j.right) for j in local if (values[j.u]^values[j.v]) != j.parity]
                if minimum_orientation(bad)[1] == 0:
                    viable.append(bit)
            if not viable:
                return "no perfect word", None
            if len(roots) == 2 and len(viable) == 1:
                assert relations.oppose(roots[0], roots[1] if viable[0] else -roots[1])
        if len(rest) == len(pending):
            break
        pending = rest
    left = [projected(j, relations) for component in pending for j in component]
    left = [j for j in left if j.u != j.v or j.parity]
    classes = [(j.u, j.v) for j in left]
    packets = [(j.left, j.right) for j in left]
    groups, _ = forest_partition(classes, packets)
    core_bits = {}
    if groups is not None:
        method = "two-class parities" if not left else "forest and pseudoforest"
        for i in groups[0]:
            j = left[i]
            assert relations.oppose(j.u, j.v if j.parity else -j.v)
    else:
        degrees = Counter(v for edge in classes for v in edge)
        if any(u == v for u, v in classes) or max(degrees.values()) > 5:
            return "outside the certificate", None
        method = "two-class elimination and degree-five flips"
        core_bits = dict.fromkeys(degrees, 0)
        while True:
            conflicts = Counter(v for j in left if core_bits[j.u]^core_bits[j.v] != j.parity for v in (j.u, j.v))
            improve = next((v for v, d in degrees.items() if 2*conflicts[v] > d), None)
            if improve is None:
                break
            core_bits[improve] ^= 1
    assignment = {v: core_bits.get(r, 0)^a for v in model.cores for r, a in [relations.root(v)]}
    word, loss = model.complete(assignment)
    assert loss == 0
    return method, word


def torus_edges(side):
    n = side**2
    for u in range(n):
        x, y = divmod(u, side)
        yield u, ((x+1) % side)*side+y, 0
        yield u, x*side+(y+1) % side, 1


def torus_rows(side, seed):
    rng = Random(seed)
    edges = [((u, 4+layer), (v, 4+layer)) for u, v, layer in torus_edges(side)]
    edges.extend(((u, 4), (u+1, 4)) for u in range(side**2-1))
    return wire_packets(side**2, [(a, b, rng.choice((-1, 1))) for a, b in edges], seed)


def paired_modules(side, seed):
    # A K3,3 connects three packets of each of two middle-core classes. A
    # fourth packet on each first class participates in the outer grid.
    rng = Random(seed)
    edges = [((2*i, 4+a), (2*i+1, 4+b))
             for i in range(side**2) for a, b in product(range(3), repeat=2)]
    edges.extend(((2*u, 7), (2*v, 7)) for u, v, _ in torus_edges(side))
    return wire_packets(2*side**2, [(a, b, rng.choice((-1, 1))) for a, b in edges], seed)


def available_packets(variables):
    return [[(2*v+side, (0 if side else 8)+packet) for packet in range(4) for side in range(2)]
            for v in range(variables)]


def diamond_gadgets(variables, clauses):
    banks = available_packets(variables)
    for signed in clauses:
        a, b, c = (abs(x)-1 for x in signed)
        tips = [banks[a].pop(), banks[a].pop()]
        middle = (banks[b].pop(), banks[c].pop())
        vertices = tips+list(middle)
        signs = [signed[0] < 0, signed[0] < 0, signed[1] < 0, signed[2] < 0]
        joins = []
        for u, v in ((0, 2), (0, 3), (1, 2), (1, 3), (2, 3)):
            joins.append((vertices[u], vertices[v], 1 if signs[u] != signs[v] else -1))
        yield tips, joins


def diamond_rows(variables, clauses):
    joins = [edge for _, edges in diamond_gadgets(variables, clauses) for edge in edges]
    return wire_packets(2*variables, joins)


def balanced_directions(edges):
    # Add an extra vertex at every odd degree, orient Euler tours, then drop
    # those extra edges. This permits two three-packet shores at a cubic vertex.
    degree = Counter(v for edge in edges for v in edge)
    extra = max(degree)+1
    augmented = list(edges)+[(v, extra) for v, d in degree.items() if d % 2]
    incident = defaultdict(list)
    for i, (u, v) in enumerate(augmented):
        incident[u].append((i, v))
        incident[v].append((i, u))
    used = set()
    result = {}
    for start in list(incident):
        stack = [start]
        while stack:
            u = stack[-1]
            while incident[u] and incident[u][-1][0] in used:
                incident[u].pop()
            if not incident[u]:
                stack.pop()
                continue
            i, v = incident[u].pop()
            used.add(i)
            if i < len(edges):
                result[i] = (u, v)
            stack.append(v)
    assert len(result) == len(edges)
    incoming = Counter(v for _, v in result.values())
    assert all(abs(2*incoming[v]-d) <= 1 for v, d in degree.items())
    return [result[i] for i in range(len(edges))]


def cut_rows(variables, edges):
    banks = available_packets(variables)
    joins = []
    for u, v in balanced_directions(edges):
        a = [banks[u].pop() for _ in range(2)]
        b = [banks[v].pop() for _ in range(3)]
        joins.extend((x, y, -1) for x, y in product(a, b))
    return wire_packets(2*variables, joins)


def lift(model, logical_bits):
    assignments = {}
    for v, bit in enumerate(logical_bits):
        articulation = 137*(2*v)+9
        root, shift = model.dsu.root(articulation)
        assert root in model.cores and root not in assignments
        assignments[root] = bit ^ shift
    return model.complete(assignments)


def partition_checks():
    rng = Random(94519)
    comparisons = 0
    for _ in range(24):
        packet_edges = rng.sample(list(combinations(range(5), 2)), 8)
        classes = [rng.randrange(3) for _ in range(5)]
        class_edges = [(classes[u], classes[v]) for u, v in packet_edges]
        for size in range(9):
            a, b = class_edges[:size], packet_edges[:size]
            result, witness = forest_partition(a, b)
            feasible = False
            all_ids = set(range(size))
            for mask in range(1 << size):
                f = {i for i in all_ids if mask >> i & 1}
                p = all_ids-f
                if rank(a, f, False) == len(f) and rank(b, p, True) == len(p):
                    feasible = True
                    break
            assert (result is not None) == feasible
            if feasible:
                assert result[0] | result[1] == all_ids and not (result[0] & result[1])
            else:
                assert len(witness) > rank(a, witness, False)+rank(b, witness, True)
            comparisons += 1
    return comparisons


def constructive_checks():
    count = 0
    for side, seed in ((3, 1), (3, 12), (4, 19)):
        for family, expected in ((torus_rows, "forest and pseudoforest"),
                                 (paired_modules, "two-class elimination and degree-five flips")):
            model = PrintedSharing(family(side, seed))
            degrees = Counter(v for j in model.joins for v in (j.u, j.v))
            assert max(degrees.values()) == (6 if family == torus_rows else 13)
            method, word = solve(model)
            assert method == expected and not any(fails(row, word) for row in model.rows)
            count += len(model.rows)
    for seed in (None, 27):
        pairs = list(product(range(4), repeat=2))
        for pattern, expected in (("common", 0), ("two rows", 2), ("one row", 1)):
            def switch(i, j):
                if pattern == "two rows":
                    return -1 if i < 2 else 1
                if pattern == "one row":
                    return -1 if (i < 2 and j < 3) or (i >= 2 and j == 3) else 1
                return 1
            rows = wire_packets(2, [((0, 4+i), (1, 4+j), switch(i, j)) for i, j in pairs], seed)
            model = PrintedSharing(rows)
            result, violation = forest_partition([(j.u, j.v) for j in model.joins],
                                                 [(j.left, j.right) for j in model.joins])
            assert result is None and violation
            roots = sorted({v for j in model.joins for v in (j.u, j.v)})
            assert len(roots) == 2
            loss = min(model.complete(dict(zip(roots, values)))[1] for values in product((0, 1), repeat=2))
            assert loss == expected
            method, word = solve(model)
            assert (method == "no perfect word") == bool(loss)
            assert bool(word) == (loss == 0)
            count += len(rows)
    return count


def input_fails(clause, bits):
    return len({bits[abs(v)-1] ^ (v < 0) for v in clause}) == 1


def loss_checks():
    cells = rows_checked = 0
    for signs in product((-1, 1), repeat=3):
        clause = tuple(s*v for s, v in zip(signs, (1, 2, 3)))
        model = PrintedSharing(diamond_rows(3, [clause]))
        for values in product((0, 1), repeat=3):
            assert lift(model, values)[1] == input_fails(clause, values)
            cells += 1
            rows_checked += len(model.rows)

    fano = sorted({tuple(sorted((i, j, i ^ j))) for i in range(1, 8) for j in range(i+1, 8)})
    assert len(fano) == 7
    model = PrintedSharing(diamond_rows(7, fano))
    best = 8
    for bits in product((0, 1), repeat=7):
        native = sum(input_fails(c, bits) for c in fano)
        assert lift(model, bits)[1] == native
        if native < best:
            best, witness = native, bits
        cells += 1
        rows_checked += len(model.rows)
    assert best == 1
    four_regular = [tuple(v+7*t for v in c) for t in range(3) for c in fano]
    four_regular += [(v, v+7, v+14) for v in range(1, 8)]
    assert set(Counter(v for c in four_regular for v in c).values()) == {4}
    assert max(Counter(pair for c in four_regular for pair in combinations(sorted(c), 2)).values()) == 1
    heavy = PrintedSharing(diamond_rows(21, four_regular))
    bits = witness+tuple(1-b for b in witness)+witness
    assert lift(heavy, bits)[1] == 3 == sum(input_fails(c, bits) for c in four_regular)
    rows_checked += len(heavy.rows)
    for edges, n in ((list(combinations(range(4), 2)), 4),
                     ([(i, i ^ (1 << j)) for i in range(8) for j in range(3) if i < (i ^ (1 << j))], 8)):
        model = PrintedSharing(cut_rows(n, edges))
        for values in product((0, 1), repeat=n):
            assert lift(model, values)[1] == sum(values[u] == values[v] for u, v in edges)
            cells += 1
            rows_checked += len(model.rows)
        method, word = solve(model)
        assert (method == "no perfect word") == (n == 4) and bool(word) == (n == 8)
    for bits in product((0, 1), repeat=7):
        counts = (sum(bits[:4]), sum(bits[3:]))
        failures = sum(r*(4-r) for r in counts)
        assert failures == 0 if len(set(bits)) == 1 else failures >= 3
    return cells+1, rows_checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=Path, help="JSON signed triples in the printed free-core family")
    args = parser.parse_args()
    if args.rows:
        method, word = solve(PrintedSharing(json.loads(args.rows.read_text())))
        print(json.dumps({"result": method, "word": word}))
    else:
        print(f"Checked {partition_checks()} matroid partitions against exhaustive colorings.")
        print(f"Checked {constructive_checks():,} printed rows on high-load tori, module grids and signed K4,4 controls.")
        cells, checks = loss_checks()
        print(f"Verified {cells} lifted NAE and cut costs against {checks:,} original row evaluations, "
              "including the 42-block degree-four source and all 128 articulation profiles.")
