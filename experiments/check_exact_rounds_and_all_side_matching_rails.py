"""Independent cut sizes, exact message delays and named outputs for the all-side circuit."""

import argparse
from array import array
from collections import Counter
from functools import partial
from itertools import permutations

from check_omitted_and_forced_bridges_on_matching_witness_gates import (
    big_cases, full_port_checks, graphic_rank, matching_counts, pack_edges, sharp_examples,
    transpose,
)
from check_weight_only_inverters_before_matching_selection import bits, incidence, rows_of
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from optimal_shared_inversions_for_matching_by_forest_parity import (
    compile_optimal_matching, forest_parity_rails,
)


def adjacency(n, g):
    adj = [[] for _ in range(2*n)]
    for bit in bits(g):
        i, j = divmod(bit.bit_length() - 1, n)
        adj[i].append((n+j, bit))
        adj[n+j].append((i, bit))
    return adj


def distances(adj, start, blocked=0):
    dist = {start: 0}
    frontier = [start]
    for v in frontier:
        for w, edge in adj[v]:
            if edge != blocked and w not in dist:
                dist[w] = dist[v]+1
                frontier.append(w)
    return dist


def forest_certificate(n, f):
    adj = adjacency(n, f)
    remaining = set(range(2*n))
    max_diameter, even = 0, True
    while remaining:
        start = next(iter(remaining))
        d = distances(adj, start)
        even = even and len(d) % 2 == 0
        remaining -= d.keys()
        furthest = max(d, key=d.get)
        max_diameter = max(max_diameter, max(distances(adj, furthest).values()))
    if not even:
        return None
    y = 0
    delays = [0] * (n*n)
    for e in bits(f):
        i, j = divmod(e.bit_length() - 1, n)
        left, right = distances(adj, i, e), distances(adj, n+j, e)
        assert not left.keys() & right.keys()
        assert (len(left) - len(right)) % 2 == 0
        delays[e.bit_length()-1] = 1 + min(max(left.values()), max(right.values()))
        if len(left) % 2:
            y |= e
    assert max(delays) == (max_diameter+1)//2
    assert all(row.bit_count() % 2 for row in rows_of(n, y) + rows_of(n, transpose(n, y)))
    return y, delays


def reference_forest(n, g):
    basis = {}
    forest = 0
    for e in bits(g):
        i, j = divmod(e.bit_length()-1, n)
        column = (1 << i) | (1 << (n+j))
        while column:
            pivot = column.bit_length()-1
            if pivot not in basis:
                basis[pivot] = column
                forest |= e
                break
            column ^= basis[pivot]
    return forest


def gate_values(c, graphs):
    nbits = c.inputs
    count = len(graphs)
    domain = (1 << count) - 1
    columns = [sum(((g >> e) & 1) << j for j, g in enumerate(graphs)) for e in range(nbits)]
    values = array('Q', columns) if count <= 64 else list(columns)
    inv = []
    for i, (op, a, b) in enumerate(zip(c.ops, c.left, c.right, strict=True), nbits):
        assert a < i and b < i
        if op == 8:
            result = values[a] & values[b]
        elif op == 14:
            result = values[a] | values[b]
        elif op == 2:
            inv.append(i)
            result = domain ^ values[a]
        else:
            assert op in (0, 1)
            result = op * domain
        values.append(result)
    assert inv == c.inversions
    return values


def word_at(values, wires, j):
    return sum(((values[w] >> j) & 1) << e for e, w in enumerate(wires))


def all_delays(n):
    size = n*n
    cases = {g: cert for g in range(1 << size)
             if graphic_rank(n, g) == g.bit_count() and (cert := forest_certificate(n, g))}
    entries = 0
    radius = Counter(max(d) for _, d in cases.values())
    for steps in range(n+1):
        c = GateList(size)
        zero, one = forest_parity_rails(c, n, list(range(size)), rounds=steps)
        assert not c.inversions
        items = list(cases.items())
        for lo in range(0, len(items), 256):
            batch = items[lo:lo+256]
            values = gate_values(c, [g for g,_ in batch])
            for j, (f, (y, delays)) in enumerate(batch):
                unresolved = sum((d > steps) << e for e, d in enumerate(delays))
                assert word_at(values, zero, j) == ((1 << size)-1) ^ (y & ~unresolved)
                assert word_at(values, one, j) == y | unresolved
                assert not unresolved & ~f
                entries += size
    return len(cases), entries, dict(radius)


def raw_audit(n, graphs, rounds=None):
    kwargs = {} if rounds is None else {'parity_builder': partial(forest_parity_rails, rounds=rounds)}
    p = compile_optimal_matching(n, **kwargs)
    assert len(p.circuit.inversions) == ((n-1)**2).bit_length()
    counts, outputs = Counter(), {}
    all_bits = (1 << (n*n)) - 1
    batch_size = 256 if n <= 4 else 64
    for lo in range(0, len(graphs), batch_size):
        batch = graphs[lo:lo+batch_size]
        wire = gate_values(p.circuit, batch)
        for j,g in enumerate(batch):
            counts['raw'] += 1
            f = reference_forest(n, g)
            assert f == word_at(wire, p.forest,j)
            d = g.bit_count()-f.bit_count()
            assert [k for k,w in enumerate(p.levels) if wire[w] >> j & 1] == [d]
            cyc = sum(e for e in bits(g) if graphic_rank(n,g^e) == f.bit_count())
            assert cyc == word_at(wire,p.cyclic,j)
            assert all_bits ^ cyc == word_at(wire,p.noncyclic,j)
            zero, one = word_at(wire,p.odd_zero,j), word_at(wire,p.odd_one,j)
            if rounds is None or rounds >= n:
                pos_all = word_at(wire,p.positive,j)
                neg_all = word_at(wire,p.negative,j)
                out_all = word_at(wire,p.incidence,j)
                assert not pos_all & neg_all and not pos_all & ~g and not out_all & ~g
                assert all(v.bit_count() <= 1 for v in rows_of(n,out_all) +
                           rows_of(n,transpose(n,out_all)))
                counts['legal partial or full matching'] += 1
            cert = forest_certificate(n,f)
            if cert is None:
                counts['odd component'] += 1
                if g == 0:
                    assert zero == one == 0
                continue
            counts['even components'] += 1
            y, delays = cert
            unresolved = 0 if rounds is None else sum((d > rounds)<<e for e,d in enumerate(delays))
            assert zero == all_bits ^ (y & ~unresolved) and one == y | unresolved
            pos, neg = word_at(wire,p.positive,j), word_at(wire,p.negative,j)
            assert pos == cyc | one and neg == (all_bits ^ cyc) & zero
            if unresolved:
                counts['conflicting forest bits'] += unresolved.bit_count()
                counts['conflicting permission pairs'] += (pos & neg).bit_count()
            else:
                assert pos ^ neg == all_bits and pos & ~g == 0
            ways, uses = matching_counts(n,g)
            if not ways:
                counts['even, no perfect matching'] += 1
                continue
            assert all(not (y & (1 << e)) if value == 0 else bool(y & (1 << e))
                       for e, value in enumerate(uses) if not (cyc >> e & 1))
            if y.bit_count() > n:
                counts['odd forest subset exceeds a matching'] += 1
            out = word_at(wire,p.incidence,j)
            legal = (out & ~g == 0 and out.bit_count() == n and
                     all(v.bit_count() == 1 for v in rows_of(n,out)+rows_of(n,transpose(n,out))))
            if not legal:
                counts['invalid returned matching'] += 1
                assert unresolved
            else:
                counts['legal returned matching'] += 1
            outputs[g] = out,d,word_at(wire,list(reversed(p.circuit.inversions)),j)
    return len(p.circuit.ops), len(p.circuit.inversions), counts, outputs


def paths(n):
    old = [(i,i) for i in range(n)] + [(i+1,i) for i in range(n-1)]
    if n <= 4:
        return sorted({pack_edges(n, ((r[i],c[j]) for i,j in old))
                       for r in permutations(range(n)) for c in permutations(range(n))})
    return [pack_edges(n, old), pack_edges(n, ((n-1-i,j) for i,j in old))]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--side-four', action='store_true')
    args = parser.parse_args()
    tested = (1,2,3,4) if args.side_four else (1,2,3)
    for n in tested:
        print('All even forests, checked edge domains, radii', n, all_delays(n), flush=True)
        gates, neg, counts, _ = raw_audit(n,range(1 << (n*n)))
        print('Original netlist on every raw graph', n,gates,neg,dict(counts),flush=True)
        graphs = paths(n)
        _, _, wrong, _ = raw_audit(n, graphs, rounds=n-1)
        assert wrong['conflicting permission pairs'] == len(graphs)
        if n == 2:
            _, _, _, early = raw_audit(2, [7], rounds=1)
            assert early[7][0] == 7
        print('Under-propagated paths', n,len(graphs),dict(wrong),flush=True)
    graphs, _ = big_cases()
    graphs += [0,*[g for g in paths(12) if g not in graphs]]
    for rounds in (None,12):
        gates, neg, counts, out = raw_audit(12, graphs, rounds)
        assert neg == 7 and counts['legal returned matching'] == len(graphs)-1
        assert counts['odd forest subset exceeds a matching']
        physical = full_port_checks(12,out,sharp_examples(12,6))
        print('Side 12 rounds, gates, inversions, outputs, named physical sites/clauses',
              rounds, gates, neg, dict(counts), physical, flush=True)
    full = (1 << 9)-1
    y, _ = forest_certificate(3, reference_forest(3,full))
    assert y.bit_count() == 5 and max(row.bit_count() for row in rows_of(3,y)) == 3
    print('Complete K3,3 odd forest subset versus matching size:', y.bit_count(),3)


if __name__ == '__main__':
    main()
