"""Price all 3^6 rotations at each received triangle, keeping full row identities.

A key retains only unsettled contact bits and the designated labels.
The value is (multiplicity, intersection of all selected labels, union, example).
Neither the formula nor the hidden paths enter the contraction.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random

import networkx as nx
from fixed_pairs_and_cycle_routed_singletons_in_the_measured_prism import PairedGraph
from satisfying_paths_in_triangles_of_paired_prism_contacts import PathFormula


def positions(mask):
    while mask:
        yield (mask & -mask).bit_length()-1
        mask &= mask-1


def record(table, key, total, low, high, sample):
    if key in table:
        t, a, b, sample = table[key]
        total, low, high = t+total, a & low, b | high
    table[key] = total, low, high, sample


def triangles(raw, taps):
    h = PairedGraph(raw, taps[0])
    assert all(len(v) == 1 for v in h.incoming.values())
    assert len(h.incoming) == len(h.vertices)
    index = {w: 1 << (i + len(taps)) for i, w in enumerate(h.endpoint)}
    rows = {}
    for i, modes in enumerate(h.cells):
        rows[i] = [(sum(1 << k for k, t in enumerate(taps) if t in v.labels)
                    + sum(index[w] for w in v.wires), sum(1 << a for a in v.labels))
                   for v in modes]
        assert len(rows[i]) == 3
    for group in nx.connected_components(h.graph):
        left = {k for _, _, k in h.graph.edges(group, keys=True)}
        assert len(group) == len(left) == 3 and all(h.graph.degree(x) == 2 for x in group)
        here = sorted(group | left)
        mask = 0
        for i in here:
            for key, _ in rows[i]:
                mask |= key
        # A wire entirely within this patch must be used at both ends or neither.
        internal = sum(index[w] for i in group for w in h.vertices[i] if h.to_edge[w] in left)
        out = {}
        for six in product(*(rows[i] for i in here)):
            key = 0
            labels = 0
            for u, v in six:
                key ^= u
                labels |= v
            if not key & internal:
                record(out, key, 1, labels, labels, labels)
        yield mask ^ internal, out


def contract(raw, taps, *, limit=100000):
    """Sum the actual raw rotations. Exponential row growth remains possible."""
    factors = list(triangles(raw, taps))
    peak = max(len(f) for _, f in factors)
    while len(factors) > 1:
        pairs = [(i, j, x & y) for i, (x, _) in enumerate(factors)
                 for j, (y, _) in enumerate(factors[:i]) if x & y]
        assert pairs, "disconnected paired patches"
        # The result is unchanged on removing a key with no matching neighbor.
        while True:
            removed = 0
            for i, j, share in pairs:
                a, b = factors[i][1], factors[j][1]
                ok = {x & share for x in a} & {x & share for x in b}
                for table in (a, b):
                    for key in list(table):
                        if key & share not in ok:
                            del table[key]
                            removed += 1
            if not removed:
                break

        def price(pair):
            i, j, share = pair
            count = Counter(x & share for x in factors[i][1])
            return (sum(count[y & share] for y in factors[j][1]),
                    (factors[i][0] ^ factors[j][0]).bit_count())

        i, j, share = min(pairs, key=price)
        mask, a = factors.pop(i)
        other, b = factors.pop(j)
        lookup = defaultdict(list)
        for x, term in a.items():
            lookup[x & share].append((x, term))
        out = {}
        for y, (t, low, high, rep) in b.items():
            for x, (u, lo, hi, witness) in lookup[y & share]:
                record(out, x ^ y, t*u, low | lo, high | hi, rep | witness)
                if len(out) > limit:
                    raise ArithmeticError("table cap reached, count unknown")
        peak = max(peak, len(out))
        factors.append((mask ^ other, out))
    mask, result = factors[0]
    assert mask == (1 << len(taps))-1
    for key, (_, low, high, sample) in result.items():
        assert not (low & ~sample or sample & ~high)
        assert all(((sample >> a) & 1) == ((key >> i) & 1) for i, a in enumerate(taps))
        ids = list(positions(sample))
        assert 3*len(ids) == len(raw)
        assert all(len({raw[a][i] for a in ids}) == len(ids) for i in range(3))
    return result, peak


def shuffle(g, flags, seed):
    order = list(range(len(g.triples)))
    Random(seed).shuffle(order)
    pos = {x: i for i, x in enumerate(order)}
    raw = [tuple((i, 7*x-81) for i, x in enumerate(g.triples[k])) for k in order]
    flag_label = [pos[min(g.labels[g.n+i][3])] for i in range(g.n)]
    return raw, [pos[1], pos[0]] + [flag_label[i] for i in flags], flag_label, order


def projected_flags(word, flag_label):
    return {i for i, tag in enumerate(flag_label) if word >> tag & 1}


def first_choices(formula, bits):
    return tuple(next((i for i, lit in enumerate(clause)
                       if bool(bits >> (abs(lit)-1) & 1) == (lit > 0)), 3)
                 for clause in formula)


def audit(p, seed):
    g = p.contacts
    ids = p.placement.ids
    raw, taps, flag_label, order = shuffle(g, [ids[i] for i in p.var], seed)
    data, peak = contract(raw, taps)
    # Only now use paths and SAT assignments for comparison.
    possible = {b: first_choices(p.clauses, b) for b in range(1 << p.n)}
    solutions = {b: leaves for b, leaves in possible.items() if 3 not in leaves}
    assert data.keys() == {2} | {4*b+1 for b in solutions}
    for key, (count, low, high, witness) in data.items():
        pair = projected_flags(low, flag_label)
        free = projected_flags(high ^ low, flag_label)
        actual = {order[i] for i in positions(witness)}
        assert count == 1 << len(free)
        if key == 2:
            assert not pair and not free and actual == p.selection()
            continue
        b = key >> 2
        route = p.active(b)
        selected = {ids[i] for i in route}
        assert pair == selected
        assert free == set(p.placement.available(route)[1])
        assert len(free) == p.pad + 2*p.n + 15*len(p.clauses)
        assert not set(ids.values()) & free
        assert p.decode(actual)[0] == b
    print("Variables, clauses, padding, triangles, peak, first choices, counts",
          p.n, len(p.clauses), p.pad, g.n//3, peak, dict(Counter(solutions.values())),
          [data[2][0], sum(x[0] for k,x in data.items() if k != 2)])
    return g.n//3, len(data), peak


def inputs():
    for rows in ((), ((1,1,1),), ((1,1,1),)*2, ((1,1,1), (-1,-1,-1))):
        yield PathFormula(1, rows)
    for signs in product((1, -1), repeat=3):
        yield PathFormula(3, (tuple(x*i for i,x in enumerate(signs, 1)),))
    yield PathFormula(2, ((1,1,-2), (-1,-1,2)))
    yield PathFormula(3, ((1,-1,1), (-1,3,2)), 2)
    yield PathFormula(4, ((1,-2,3), (-1,-2,-3), (2,3,4), (-3,-2,-1)), 4)


if __name__ == "__main__":
    trials = [audit(p, 3742+i) for i, p in enumerate(inputs())]
    print("Files, rotations, selected representatives, peak",
          len(trials), sum(x[0]*729 for x in trials),
          sum(x[1] for x in trials), max(x[2] for x in trials))
