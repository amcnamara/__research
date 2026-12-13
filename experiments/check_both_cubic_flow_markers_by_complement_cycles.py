"""Census from the numbered service labels. Physical lane counts stay symbolic."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
from math import prod
import networkx as nx
import numpy as np

from cographic_local_normals import expand_vertex
from tripartite_prism_groups_on_a_cubic_torus import build, signs, forward
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard
from check_received_xor_groups_on_the_cubic_prism_torus import close_rows


def source(negative):
    g = nx.cycle_graph(10)
    g.add_edges_from((i, i + 5) for i in range(5))
    if negative:
        g = nx.petersen_graph()
    v, e = expand_vertex(10, sorted(g.edges()), 0)
    m = len(e)
    raw = [
        c for x in range(v) for t in (
            0,
            m) for c in signs(
            tuple(
                t + j for j,
                a in enumerate(
                    e,
                    1) if x in a),
            0)]
    n, rows = build(2 * m, raw)
    return n, rows + tuple((i, i + m) for i in range(1, m + 1))


def digest(rec):
    return sha256(np.array(rec.triples, dtype='<i4').tobytes()).hexdigest()


def classify(n, rows):
    """Extract the matching and both parity layers from signed clauses only."""
    binary = [r for r in rows if len(r) == 2]
    ternary = [r for r in rows if len(r) == 3]
    assert len(binary) + len(ternary) == len(rows)
    counts = Counter(abs(i) for row in binary for i in row)
    sel = {x for x, k in counts.items() if k == 2}
    helpers = sorted(counts.keys() - sel)
    assert len(helpers) == 4
    opponent = {}
    other = []
    for r in binary:
        if set(r) <= sel:
            x, y = r
            assert x != y and x not in opponent and y not in opponent
            opponent[x] = y
            opponent[y] = x
        else:
            other.append(r)
    assert opponent.keys() == sel
    keep = []
    for bits in product((0, 1), repeat=4):
        base = dict(zip(helpers, bits))
        left = [r for r in other if not any(abs(i) in base and base[abs(i)] == (i > 0) for i in r)]
        if not left:
            keep.append(base)
        else:
            assert any(set(map(abs, r)) <= base.keys() for r in left)
    fixed, = keep
    # Find private pieces by deleting binary names. Do not use their old numbers.
    parts = nx.Graph()
    parts.add_nodes_from(set(range(1, n + 1)) - counts.keys())
    for r in ternary:
        names = set(map(abs, r)) - sel
        assert len(names) >= 2 and names <= parts.nodes
        parts.add_edges_from(combinations(names, 2))
    masks = {i: sum(1 << w for w in range(512) if (w >> i) & 1) for i in range(9)}
    bytriple = defaultdict(list)
    assigned = 0
    for part in nx.connected_components(parts):
        assert len(part) == 9
        island = sorted(part)
        rows0 = [r for r in ternary if any(abs(x) in part for x in r)]
        assigned += len(rows0)
        tri = tuple(sorted({abs(x) for r in rows0 for x in r} - part))
        assert len(tri) == 3 and set(tri) <= sel
        options = {}
        allbits = (1 << 512) - 1
        for word in product((0, 1), repeat=3):
            literals = {x: masks[j] for j, x in enumerate(island)}
            literals.update({x: b * allbits for x, b in zip(tri, word)})
            live = allbits
            for r in rows0:
                good = 0
                for x in r:
                    good |= literals[abs(x)] ^ (allbits if x < 0 else 0)
                live &= good
            options[word] = live
        bytriple[tri].append((island, options))
    assert assigned == len(ternary)
    one = 11**3 * 42
    vs = defaultdict(set)
    for tri, pieces in bytriple.items():
        assert len(pieces) == 4
        for bits in product((0, 1), repeat=3):
            w = prod(t[bits].bit_count() for _, t in pieces)
            assert w == one * (sum(bits) % 2 == 0)
        for x in tri:
            vs[x].add(tri)
    assert vs.keys() == sel and all(len(e) == 2 for e in vs.values())
    full = nx.Graph()
    for x, (a, b) in vs.items():
        assert not full.has_edge(a, b)
        full.add_edge(a, b, name=x)
    left, right = sorted(nx.connected_components(full), key=min)
    assert {tuple(sorted(opponent[x] for x in tri)) for tri in left} == right
    g = full.subgraph(left).copy()

    def primary(letters):
        w = fixed.copy()
        assert set(letters.values()) == {1, 2, 3}
        for x, c in letters.items():
            w[x] = c & 1
            w[opponent[x]] = c >> 1
        for tri, pieces in bytriple.items():
            bits = tuple(w[x] for x in tri)
            for island, t in pieces:
                low = t[bits] & -t[bits]
                assert low
                pick = low.bit_length() - 1
                w.update({x: (pick >> i) & 1 for i, x in enumerate(island)})
        assert len(w) == n and all(any(w[abs(x)] == (x > 0) for x in r) for r in rows)
        return tuple(w[i] for i in range(1, n + 1))

    return g, one**len(bytriple), primary


def matchings(g):
    """Fix the class of color 1, then alternate the two other labels."""
    def rec(left, chosen):
        if not left:
            yield chosen
            return
        u = min(left)
        for v in sorted(set(g[u]) & left):
            yield from rec(left - {u, v}, chosen + [(u, v)])
    seen = Counter()
    witnesses = []
    for matching in rec(set(g), []):
        h = g.copy()
        h.remove_edges_from(matching)
        parts = nx.cycle_basis(h)
        seen[tuple(sorted(map(len, parts)))] += 1
        if any(len(c) % 2 for c in parts):
            continue
        for signs0 in product((0, 1), repeat=len(parts)):
            word = {g[u][v]['name']: 1 for u, v in matching}
            for cycle, b in zip(parts, signs0):
                for j, v in enumerate(cycle):
                    word[g[cycle[j - 1]][v]['name']] = 2 + ((j + b) & 1)
            assert all({word[g[x][y]['name']] for y in g[x]} == {1, 2, 3} for x in g)
            witnesses.append(word)
    return seen, witnesses


def dimensions(m):
    """Return symbolic exponents at the minimal even prism side."""
    v = 9 * m
    used = 3 + 3 * v
    edges = 6 * ((used + 5) // 6)
    bundles = 38 * edges // 3
    links = 2 + 4 * v
    loose = 29 * (bundles - links) - 14
    # log2 and log3 factors of the floor multiplicity, followed by minus
    # the log2 upper bound on the unsupported mass at the registered power.
    return v + loose, edges - used + 3, 7 * (2 * bundles + 31) + v - (bundles - links)


def replay(rec, negative, inv):
    guard = SignedGuard(rec, allow_rail_first=True)
    g, scale, fill = classify(guard.n, guard.clauses)
    profile, words = matchings(g)
    assert (guard.n, len(guard.clauses), len(rec.triples)) == (904, 2940, 470988)
    assert scale == 55902**24
    assert dimensions(len(rec.triples)) == (4183788536, 6, 2115208315)
    assert rec.marker == 1 - inv and rec.inverted == inv
    if negative:
        assert profile == {(5, 7): 6, (3, 9): 2} and not words
        expected = '3f78b4123dad2cafb3a0028a115540a7b4b1df74502d4a1309b5f97eae3a58dd'
    else:
        assert profile == {(12,): 8, (4, 8): 3, (6, 6): 2}
        assert len({tuple(sorted(w.items())) for w in words}) == len(words) == 36
        assert 2**383 < len(words) * scale < 2**384
        expected = 'f82ac77f672e446c1cf6bda866b2505b36bf72005e62cebb617df0c0c13ac73d'
    assert digest(rec) == expected
    close_rows(rec, guard, None)
    for word in words:
        close_rows(rec, guard, fill(word))
    print(negative, inv, profile, len(words), len(words) * scale, expected, flush=True)
    return guard.clauses


def canonical(rows):
    return Counter(tuple(sorted(row)) for row in rows)


if __name__ == '__main__':
    for negative, inv in product((False, True), repeat=2):
        n, rows = source(negative)
        observed = forward(n, rows, inv)
        assert canonical(replay(observed, negative, inv)) == canonical(rows)
