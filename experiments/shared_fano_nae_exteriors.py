"""Reconstruct wired Fano NAE blocks from signed, unlabeled rows."""

import argparse
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from random import Random

from gram_on_a_linear_nae_core import copy, source
from signed_nae_clause_orbits import Parities, normalized


def fails(row, word):
    return len({word[abs(lit)] ^ (lit < 0) for lit in row}) == 1


@dataclass
class Packet:
    ports: tuple
    outside: tuple
    profile: tuple
    default: dict


def packet_table(rows, outside):
    ports = tuple(sorted({abs(x) for row in rows for x in row}-set(outside)))
    assert len(rows) == 6 and len(ports) == 3
    feasible = {}
    for port_values in product(range(2), repeat=3):
        word = dict(zip(ports, port_values))
        losses = {}
        for private in product(range(2), repeat=4):
            word.update(zip(outside, private))
            losses[private] = sum(fails(row, word) for row in rows)
        good = [private for private, loss in losses.items() if loss == 0]
        if good:
            assert len(good) == 5
            default = tuple(int(sum(w[i] for w in good) > 2) for i in range(4))
            for w, loss in losses.items():
                exceptions = sum(x != y for x, y in zip(w, default))
                assert loss == comb(exceptions, 2)
            feasible[port_values] = default
    assert len(feasible) == 2
    profile = min(feasible)
    inverse = tuple(1-t for t in profile)
    assert feasible[inverse] == tuple(1-t for t in feasible[profile])
    return Packet(ports, outside, profile, dict(zip(outside, feasible[profile])))


def recognize(rows):
    degree = Counter(abs(x) for row in rows for x in row)
    exterior = {v for v, d in degree.items() if d in (3, 6)}
    pairs, body = {}, []
    neighbors = defaultdict(set)
    for row in rows:
        ends = sorted(abs(x) for x in row if abs(x) in exterior)
        if not ends:
            body.append(row)
            continue
        assert len(ends) == 2
        a, b = ends
        assert (a, b) not in pairs
        pairs[a, b] = row
        neighbors[a].add(b)
        neighbors[b].add(a)
    packets = []
    for a in sorted(exterior):
        for triple in combinations(sorted(v for v in neighbors[a] if v > a), 3):
            if all(y in neighbors[x] for x, y in combinations(triple, 2)):
                outside = (a,)+triple
                packet_rows = [pairs[x,y] for x, y in combinations(outside, 2)]
                packets.append(packet_table(packet_rows, outside))
    assert 6*len(packets) == len(pairs)
    return packets, body


def quotient_body(packets, body):
    dsu = Parities({abs(x) for row in body for x in row})
    for p in packets:
        first = p.ports[0]
        for other, value in zip(p.ports[1:], p.profile[1:]):
            assert dsu.oppose(first, other if value else -other)
    counts = Counter()
    for row in body:
        projected = []
        for x in row:
            root, parity = dsu.root(abs(x))
            projected.append(-root if parity ^ (x < 0) else root)
        counts[normalized(projected)] += 1
    assert set(counts.values()) == {4}
    degree = Counter(abs(x) for row in counts for x in row)
    core = {v for v, d in degree.items() if d in (8, 16)}
    return list(counts), dsu, degree, core


def fill_body(rows, degree, core_values):
    word = {v: core_values.get(v, 0) for v in degree}
    primaries, helpers = [], []
    for row in rows:
        private = [abs(x) for x in row if degree[abs(x)] == 1]
        if private:
            assert len(private) == 1
            helpers.append((row, private[0]))
        else:
            edge = [abs(x) for x in row if degree[abs(x)] == 7]
            assert len(edge) == 1
            primaries.append((row, edge[0]))
    for row, pivot in primaries+helpers:
        if fails(row, word):
            word[pivot] ^= 1
    assert not any(fails(row, word) for row in rows)
    return word


def minimum_orientation(edges):
    # Each tuple contains distinct allowed paying endpoints of one conflict.
    payer = [a for a, _ in edges]
    load = Counter(payer)
    while True:
        moves = defaultdict(list)
        for i, (a, b) in enumerate(edges):
            moves[payer[i]].append((b if payer[i] == a else a, i))
        improved = False
        for start in list(load):
            if load[start] < 2:
                continue
            queue = deque([start])
            parent = {start: None}
            target = None
            while queue and target is None:
                current = queue.popleft()
                for other, edge in moves[current]:
                    if other in parent:
                        continue
                    parent[other] = (current, edge)
                    if load[other] <= load[start]-2:
                        target = other
                        break
                    queue.append(other)
            if target is not None:
                load[target] += 1
                load[start] -= 1
                while target != start:
                    previous, edge = parent[target]
                    payer[edge] = target
                    target = previous
                improved = True
                break
        if not improved:
            return payer, sum(comb(d, 2) for d in load.values())


def reconstruct(rows, adjust_ports=True):
    packets, body = recognize(rows)
    quotient, dsu, degree, core = quotient_body(packets, body)
    assignments = {v: 0 for v in core}
    owners = defaultdict(list)
    for i, p in enumerate(packets):
        for site in p.outside:
            owners[site].append(i)
    assert all(len(lst) in (1,2) for lst in owners.values())
    joins = [(w, i, j) for w, lst in owners.items() if len(lst) == 2 for i, j in [lst]]
    roots = [dsu.root(p.ports[0]) for p in packets]
    class_degree = Counter(roots[i][0] for _, *ends in joins for i in ends)
    free = (all(r in core and d <= 4 for r, d in class_degree.items()) and
            all(roots[i][0] != roots[j][0] for _, i, j in joins))
    flips = 0
    while True:
        filled = fill_body(quotient, degree, assignments)
        defaults = [{v: bit ^ filled[r] ^ shift for v, bit in p.default.items()}
                    for p, (r, shift) in zip(packets, roots)]
        conflicts = [(w, i, j) for w, i, j in joins if defaults[i][w] != defaults[j][w]]
        payers, loss = minimum_orientation([(i, j) for _, i, j in conflicts])
        if not (loss and adjust_ports and free):
            break
        bad = Counter(roots[i][0] for _, *ends in conflicts for i in ends)
        root = next(r for r, d in class_degree.items() if 2*bad[r] > d)
        assignments[root] ^= 1
        flips += 1
        assert flips <= len(joins)
    word = {v: filled[r] ^ shift for v in dsu.parent for r, shift in [dsu.root(v)]}
    word.update({v: defaults[lst[0]][v] for v, lst in owners.items()})
    for (w, i, j), payer in zip(conflicts, payers):
        word[w] = defaults[j if payer == i else i][w]
    assert sum(fails(row, word) for row in rows) == loss
    return word, loss, flips, len(packets), len(joins)


def wire_packets(k, connections, seed=None):
    """Build the original block chain with signed, pairwise exterior identifications."""
    rows, spec = source()
    all_rows, outer_lists = [], []
    end = last = 0
    for j in range(k):
        labels = {}
        for site in range(1,139):
            if j and site == 1:
                labels[site] = last
            else:
                end += 1
                labels[site] = end
        last = labels[copy(2,0)]
        all_rows.extend(tuple(labels[abs(x)]*(1 if x > 0 else -1) for x in row) for row in rows)
        outer_lists.append([[labels[v] for v in exterior] for _, exterior in spec])
    replaced = {}
    for (i, left), (j, right), sign in connections:
        a, b = outer_lists[i][left].pop(), outer_lists[j][right].pop()
        replaced[b] = sign*a
    wired = [tuple(replaced.get(abs(x), abs(x))*(1 if x > 0 else -1) for x in row)
             for row in all_rows]
    incidence = Counter(tuple(sorted((abs(a),abs(b)))) for row in wired for a,b in combinations(row,2))
    assert max(incidence.values()) == 1
    if seed is None:
        return wired
    rng = Random(seed)
    sites = sorted({abs(x) for row in wired for x in row})
    labels = list(range(1, len(sites)+1))
    rng.shuffle(labels)
    mapping = {v: j*rng.choice((-1,1)) for v, j in zip(sites, labels)}
    shuffled = []
    for row in wired:
        sign = rng.choice((-1,1))
        transformed = [sign*(1 if x > 0 else -1)*mapping[abs(x)] for x in row]
        rng.shuffle(transformed)
        shuffled.append(tuple(transformed))
    rng.shuffle(shuffled)
    return shuffled


def instance(k, edge_list, chosen, signs, seed=None):
    connections = [((i, chosen[i]), (j, chosen[j]), sign)
                   for (i, j), sign in zip(edge_list, signs)]
    return wire_packets(k, connections, seed)


def controls():
    comparisons = 0
    all_edges = list(combinations(range(4), 2))
    for mask in range(1 << len(all_edges)):
        edges = [e for i, e in enumerate(all_edges) if mask >> i & 1]
        _, loss = minimum_orientation(edges)
        exact = min(sum(comb(d,2) for d in Counter(p).values()) for p in product(*edges))
        assert loss == exact
        comparisons += 1
    fixtures = []
    for k in (3, 5):
        cycle = [(i,(i+1) % k) for i in range(k)]
        fixtures.append((k, cycle, [4*(i%6) for i in range(k)]))
    cube = [(i,i ^ (1 << j)) for i in range(8) for j in range(3) if i < (i ^ (1 << j))]
    fixtures.extend(((4, all_edges, [4]*4), (8, cube, [4]*8),
                     (5, list(combinations(range(5),2)), [4]*5)))
    rows_checked = successes = 0
    for k, edges, selected in fixtures:
        for seed in (1, 13, 27):
            rng = Random(seed)
            rows = instance(k, edges, selected, [rng.choice((-1,1)) for _ in edges], seed)
            _, loss, _, packets, joins = reconstruct(rows)
            assert (loss, packets, joins) == (0, 24*k, len(edges))
            rows_checked += len(rows)
            successes += 1
    adverse = []
    for k, edges, selected in fixtures[2:]:
        rows = instance(k, edges, selected, [-1]*len(edges))
        _, before, _, _, _ = reconstruct(rows, adjust_ports=False)
        _, after, flips, _, _ = reconstruct(rows)
        assert before == len(edges)-k and after == 0 and flips > 0
        adverse.append((k, before, after))
    print("Exact fixed-port orientation problems:", comparisons)
    print("Relabeled signed instances:", successes, "literal row checks:", rows_checked)
    print("Adverse fixed-port and joint native losses:", adverse)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=Path, help="JSON array of signed ternary rows of the stated family")
    args = parser.parse_args()
    if args.rows:
        rows = json.loads(args.rows.read_text())
        word, loss, flips, _, _ = reconstruct(rows)
        print(json.dumps({"word": word, "native_loss": loss, "core_flips": flips}))
    else:
        controls()


if __name__ == "__main__":
    main()
