"""Exact controls for adaptive chart tests, small-shore positivity and row search."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

import averaged_guard_metrics as metric
from signed_guard_extensions import atoms_and_edges, compiled_gates, read, syndrome


def classical_control():
    atoms, ports = atoms_and_edges(metric.EDGES, metric.CHARGE)
    words = []
    for word in product(range(4), repeat=4):
        mask = syndrome([atoms[v][a] for v, a in enumerate(word)], ports)
        if mask.bit_count() == 1:
            words.append((word, mask))
    trees, max_tv = 0, Fraction()
    # Each test's second read depends on the first observed atom event.
    for a, b, c in product(range(4), repeat=3):
        if a == b or a == c:
            continue
        for i, j, k in product(range(4), repeat=3):
            full, chart = Counter(), Counter()
            for word, mask in words:
                first = int(word[a] == i)
                v, chosen = (c, k) if first else (b, j)
                leaf = (first, int(word[v] == chosen))
                full[leaf] += 1
                if mask != 1 << metric.EDGES.index(tuple(sorted((a, v)))):
                    chart[leaf] += 1
            # Five allowed mismatch edges for each leaf, each with eight stars.
            assert sum(chart.values()) == 40
            tv = sum(abs(Fraction(full[leaf], 48)-Fraction(chart[leaf], 40))
                     for leaf in full.keys() | chart.keys())/2
            assert tv <= Fraction(1, 6)
            max_tv = max(max_tv, tv)
            trees += 1
    return trees, max_tv


def moment_control():
    edges = [(v, 7+(v+d)%7) for v in range(7) for d in (0, 1, 3)]
    atoms, _ = atoms_and_edges(edges, [1]+[0]*13)
    incident = [[i for i, edge in enumerate(edges) if v in edge] for v in range(14)]
    all_sites = (1 << 14)-1
    boundary = [0]*(1 << 14)
    small = {}
    for mask in range(1 << 14):
        if mask:
            bit = mask & -mask
            boundary[mask] = boundary[mask ^ bit] ^ sum(1 << e for e in incident[bit.bit_length()-1])
        if mask.bit_count() <= 7 and boundary[mask].bit_count() <= 4:
            assert mask.bit_count() <= 2
            small[boundary[mask]] = -1 if mask & 1 else 1

    pairs = [sum(1 << i for i in support) for k in range(3)
             for support in combinations(range(21), k)]
    leaders, blocks = [], {}
    for a in pairs:
        root = next((b for b in leaders if a ^ b in small), a)
        if root == a:
            leaders.append(a)
        blocks[a] = (root, small[a ^ root])
    checked = 0
    for a, b in product(pairs, repeat=2):
        expected = blocks[a][1]*blocks[b][1] if blocks[a][0] == blocks[b][0] else 0
        assert small.get(a ^ b, 0) == expected
        checked += 1

    # Uniform parity solutions for all fourteen single charge corrections.
    columns = [(1 << v) ^ (1 << w) for v, w in edges]
    pivot, cycles = {}, []
    for j, col in enumerate(columns):
        vec = 1 << j
        while col and col.bit_length() in pivot:
            val, prev = pivot[col.bit_length()]
            col ^= val
            vec ^= prev
        if col:
            pivot[col.bit_length()] = (col, vec)
        else:
            cycles += [vec]
    assert len(cycles) == 8
    kernel = [0]
    for cycle in cycles:
        kernel += [a ^ cycle for a in kernel]
    chart = {}
    for w in range(14):
        rhs, shift = 1 ^ (1 << w), 0
        while rhs:
            col, base = pivot[rhs.bit_length()]
            rhs ^= col
            shift ^= base
        chart[w] = [a ^ shift for a in kernel]

    def giant(removed):
        remaining = all_sites ^ sum(1 << v for v in removed)
        while remaining:
            sites = remaining & -remaining
            while True:
                expanded = sites
                for edge in columns:
                    if edge & sites:
                        expanded |= edge & remaining
                if expanded == sites:
                    break
                sites = expanded
            if sites.bit_count() > 7:
                return (sites & -sites).bit_length()-1
            remaining ^= sites
        raise AssertionError(removed)

    rng = Random(51537)
    tests = 0
    for _ in range(256):
        choices = [(rng.randrange(14), rng.randrange(1, 16)) for _ in range(rng.randrange(1, 5))]
        missing = giant({v for v, _ in choices})
        poly = {0: 1}
        for v, mask in choices:
            selected = [a for j, a in enumerate(atoms[v]) if mask >> j & 1]
            coeffs = {0: len(selected)}
            coeffs.update({1 << e: sum(1-2*a[j] for a in selected)
                           for j, e in enumerate(incident[v])})
            next_poly = defaultdict(int)
            for i, c in poly.items():
                for j, d in coeffs.items():
                    next_poly[i ^ j] += c*d
            poly = next_poly
        moment = Fraction(sum(c*small.get(i, 0) for i, c in poly.items()), 4**len(choices))
        accepted = 0
        for word in chart[missing]:
            chosen = [atoms[v].index(tuple((word >> e) & 1 for e in incident[v])) for v, _ in choices]
            accepted += all(mask >> a & 1 for a, (_, mask) in zip(chosen, choices))
        assert moment == Fraction(accepted, len(chart[missing]))
        tests += 1
    return checked, len(leaders), tests


def grover_control():
    pts, _ = metric.compiled_group([0])
    ids = {x: i for i, x in enumerate(pts)}
    # Last 24p rows are the private guards, after the sixteen scalar sums.
    sums = [tuple(ids[x] for x in gate) for gate in compiled_gates([0])[16:]]
    assert len(sums) == 24
    atoms, ports = atoms_and_edges(metric.EDGES, metric.CHARGE)
    failures = Counter()
    for word in product(range(4), repeat=4):
        mask = syndrome([atoms[v][i] for v, i in enumerate(word)], ports)
        if mask.bit_count() != 1:
            continue
        bits = [read(pt[0], word) for pt in pts]
        f = 0
        for i, j, k in sums:
            a, b, c = bits[i], bits[j], bits[k]
            f += sum(mid not in (left, right)
                     for mid, left, right in ((a,0,c), (b,0,c), (0,a,b), (c,a,b)))
        assert 1 <= f <= 24
        failures[f] += 1
    B = 96
    q = 2
    for f in range(B+1):
        z = Fraction(f, B)
        # Uniform amplitudes multiplied by sqrt(B), one value per class.
        good, bad = Fraction(1), Fraction(1)
        for _ in range(q):
            mean = (1-z)*bad-z*good
            good, bad = 2*mean+good, 2*mean-bad
        assert z*good**2 == z*(5-20*z+16*z*z)**2
    return dict(failures), B+1


if __name__ == '__main__':
    print('Adaptive trees and maximum transcript TV:', classical_control())
    print('Character Gram entries, rank-one blocks, direct chart products:', moment_control())
    print('Active failure histogram and exact two-step Grover probabilities:', grover_control())
