"""Count frontend fibers and measure one fixed quartet on two known-perfect encodings."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt, prod

from three_site_marginals_and_four_site_color_readout import make_formula, loss as final_loss


COLORS = range(3)
TRIANGLES = {lits: [tri for tri in permutations(COLORS) if all(a != b for a, b in zip(tri, lits))]
             for lits in product(COLORS, repeat=3)}
DIAMONDS = {(r, s): [(a, b) for a, b in permutations(COLORS, 2) if r not in (a, b) and s not in (a, b)]
            for r, s in product(COLORS, repeat=2)}


def graph(n, rows, ref_count, wires):
    # First 3n nodes are (reference, positive literal, negative literal).
    references = [3*i for i in range(n)] + list(range(3*n, 3*n+ref_count-n))
    nodes = 3*n+ref_count-n
    edges = []
    for i in range(n):
        edges.extend(combinations(range(3*i, 3*i+3), 2))
    attachments = []
    for row in rows:
        lits = [3*(abs(lit)-1) + (2 if lit < 0 else 1) for lit in row]
        attachments.append(lits)
        edges.extend(combinations(range(nodes, nodes+3), 2))
        edges.extend((nodes+j, v) for j, v in enumerate(lits))
        nodes += 3
    for i, j in wires:
        a, b = references[i], references[j]
        edges.extend([(nodes, nodes+1), (a, nodes), (a, nodes+1), (b, nodes), (b, nodes+1)])
        nodes += 2
    assert len(edges) == len(set(tuple(sorted(e)) for e in edges))
    return nodes, edges, attachments


def margulis(n):
    q = 1 + isqrt(n-1)
    wires = []
    for x, y in product(range(q), repeat=2):
        source = q*x+y
        for i, j in [(x+2*y, y), (x+2*y+1, y), (x, y+2*x), (x, y+2*x+1)]:
            target = q*(i % q)+(j % q)
            if source != target:
                wires.append((source, target))
    reach = {0}
    for _ in range(q*q):
        reach.update(v for a, b in wires if a in reach or b in reach for v in (a, b))
    assert len(reach) == q*q
    return q*q, wires


def primary(n, word, ref):
    palette = [c for c in COLORS if c != ref]
    out = []
    for i in range(n):
        bit = word >> i & 1
        out.extend((ref, palette[bit], palette[1-bit]))
    return out


def fiber(n, rows, word, ref, wires):
    data = primary(n, word, ref)
    literal = lambda lit: data[3*(abs(lit)-1)+(2 if lit < 0 else 1)]
    return (prod(len(TRIANGLES[tuple(map(literal, row))]) for row in rows)
            * len(DIAMONDS[ref, ref])**len(wires))


def first_coloring(n, rows, word, ref, reference_count, wires):
    data = primary(n, word, ref) + [ref]*(reference_count-n)
    for row in rows:
        lits = tuple(data[3*(abs(lit)-1)+(2 if lit < 0 else 1)] for lit in row)
        data.extend(TRIANGLES[lits][0])
    for _ in wires:
        data.extend(DIAMONDS[ref, ref][0])
    return data


def word_loss(word, rows):
    return sum(len({(word >> (abs(lit)-1) & 1) ^ (lit < 0) for lit in row}) == 1 for row in rows)


def backtrack_frontend(n, rows):
    # Full proper-color enumeration on a chain-synchronized instance,
    # independent of the private completion multiplication.
    wires = [(i, i+1) for i in range(n-1)]
    nodes, edges, _ = graph(n, rows, n, wires)
    adjacent = [set() for _ in range(nodes)]
    for a, b in edges:
        adjacent[a].add(b)
        adjacent[b].add(a)
    counts = Counter()
    def visit(data):
        if len(data) == nodes:
            ref = data[0]
            assert all(data[3*i] == ref for i in range(n))
            palette = [c for c in COLORS if c != ref]
            bits = sum(palette.index(data[3*i+1]) << i for i in range(n))
            counts[bits, ref] += 1
            return
        v = max((v for v in range(nodes) if v not in data),
                key=lambda u: (len({data[w] for w in adjacent[u] if w in data}), len(adjacent[u])))
        available = set(COLORS) - {data[w] for w in adjacent[v] if w in data}
        for c in available:
            data[v] = c
            visit(data)
            del data[v]
    visit({})
    for x, r in product(range(1 << n), COLORS):
        actual = fiber(n, rows, x, r, wires)
        assert counts[x, r] == actual == (0 if word_loss(x, rows) else 1 << (len(rows)+len(wires)))
    return sum(counts.values())


def sign_data(colors, phases):
    return sum((phases[i] ^ (j != 0 and j != c+1)) << (4*i+j)
               for i, c in enumerate(colors) for j in range(4))


def edge_fibers():
    rows, _ = make_formula(2, [(0, 1)])
    checked = 0
    for colors in product(COLORS, repeat=2):
        for phases in product(range(2), repeat=2):
            base = sign_data(colors, phases)
            count = sum(final_loss(base | z << 8, rows) == 0 for z in range(64))
            assert count == (4 if colors[0] != colors[1] else 0)
            checked += 64
    return checked


def full_word(coloring, edges):
    rows, helpers = make_formula(len(coloring), edges)
    phases = [i & 1 for i in range(len(coloring))]
    word = sign_data(coloring, phases)
    for j, (u, v, t, neg) in enumerate(helpers, 4*len(coloring)):
        bit = 0
        if coloring[u] == t:
            bit = 1 ^ phases[u]
        elif coloring[v] == t:
            bit = 1 ^ phases[v] ^ neg
        word |= bit << j
    assert final_loss(word, rows) == 0
    return word


def quartet(word, u, v, t):
    return (-1)**sum(word >> (4*i+j) & 1 for i in (u, v) for j in (0, t+1))


def nand(a, b, z, r):
    assert len({abs(v) for v in (a, b, z, r)}) == 4
    return [(a, b, z), (a, z, r), (b, z, r)]


def controlled(which):
    # Relative to r, z=NAND(a,b), h=NAND(!z,+/-a). Thus !h is the old F.
    r, a, b, z, h, q = range(1, 7)
    rewards = range(7, 11)
    rows = nand(a, b, z, r) + nand(-z, which*a, h, r)
    rows += [(-q, -h, r)] + [(-t, q, r) for t in rewards]
    n = 10
    nr, wires = margulis(n)
    nodes, edges, _ = graph(n, rows, nr, wires)
    # p_q and the negative literal of r are equal iff the selector is active.
    u, v, t = 3*(q-1)+1, 3*(r-1)+2, 1
    signal = active_weight = total = 0
    counts = Counter()
    constant = (1 << (len(rows)+len(wires))) * (1 << nodes) * 4**len(edges)
    for word in range(1 << n):
        good = not word_loss(word, rows)
        x = [(word >> i & 1) ^ (word & 1) for i in range(n)]
        expected = (x[z-1] == 1-x[a-1]*x[b-1]
                    and x[h-1] == 1-(1-x[z-1])*(x[a-1] if which == 1 else 1-x[a-1])
                    and (not x[q-1] or not x[h-1]) and (x[q-1] or not any(x[6:])))
        assert good == expected
        counts[x[q-1]] += good
        full_fiber = 0
        for ref in COLORS:
            mult = fiber(n, rows, word, ref, wires) * (1 << nodes) * 4**len(edges)
            full_fiber += mult
            if mult:
                colors = primary(n, word, ref)
                assert (colors[u] == colors[v]) == bool(x[q-1])
                bits = sign_data(colors, [i % 2 for i in range(len(colors))])
                signal += mult*quartet(bits, u, v, t)
                total += mult
                active_weight += mult*x[q-1]
        assert full_fiber == (3*constant if good else 0)

    # A known complete satisfying word is constructed uniformly in the old answer.
    planted = (1 << (z-1)) | (1 << (h-1))
    assert not word_loss(planted, rows)
    coloring = first_coloring(n, rows, planted, 0, nr, wires)
    assert len(coloring) == nodes and all(coloring[i] != coloring[j] for i, j in edges)
    full = full_word(coloring, edges)
    assert quartet(full, u, v, t) in (-1, 1)
    p, ey = Q(active_weight, total), Q(signal, total)
    assert (1+3*ey)/4 == p
    assert counts[0] == 8 and counts[1] == (32 if which == 1 else 0)
    assert ey == (Q(11, 15) if which == 1 else -Q(1, 3))
    return p, ey, nodes, len(edges)


def main():
    for r, s in product(COLORS, repeat=2):
        assert len(DIAMONDS[r,s]) == 2*(r == s)
        available = [v for v in COLORS if v != r]
        for lits in product(available, repeat=3):
            assert len(TRIANGLES[lits]) == 2*(len(set(lits)) == 2)
    tiny = backtrack_frontend(3, [(1,-2,3)])
    connected = backtrack_frontend(4, [(1,-2,3), (-1,3,4)])
    checked = edge_fibers()
    yes, no = controlled(1), controlled(-1)
    assert yes[2:] == no[2:]
    print(f"Complete tiny frontend colorings={tiny}, {connected}; local helper assignments={checked}.")
    print(f"Known-perfect graphs on {yes[2]} vertices and {yes[3]} edges: "
          f"active probabilities={yes[0]},{no[0]}; same quartet means={yes[1]},{no[1]}.")


if __name__ == "__main__":
    main()
