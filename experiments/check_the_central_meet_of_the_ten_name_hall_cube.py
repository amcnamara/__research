"""Use complete ten-sets throughout the three-block Hall test.

The lower check uses no extracted words, prior local prices or face majorities.
The upper check imports the published gate list and reads it independently.
"""
from collections import Counter
from itertools import combinations, product


F = 511
AXES = range(3)
V = tuple(range(8))
EDGES = [(u, u+(1 << j), j) for u in V for j in AXES if not u >> j & 1]
PARALLELS = [(i, j) for (i, (u, _, t)), (j, (v, _, s))
             in combinations(enumerate(EDGES), 2) if t == s and (u ^ v).bit_count() == 1]


def cells(g):
    while g:
        bit = g & -g
        yield bit.bit_length()-1
        g -= bit


def catalogue():
    """Filter all original membership words by just the immutable permissions."""
    out = {}
    for ids in combinations(range(18), 10):
        free = set()
        for i, j in combinations(ids, 2):
            if not i < 9 <= j:
                continue
            a, r = divmod(i, 3)
            b, c = divmod(j-9, 3)
            if a < b:
                break
            if a == b:
                free.add(9*a+3*r+c)
        else:
            tag, = {j//9 for j in free}
            need = sum(1 << (j % 9) for j in free)
            out[sum(1 << i for i in ids)] = tag, need
    assert len(out) == 198
    return out


def puncture(i):
    return F ^ (1 << i)


def aligned(i, j):
    return i//3 == j//3 or i % 3 == j % 3


class Ten:
    def __init__(self):
        self.raw = catalogue()
        self.menu = []
        self.common = {}
        self.fav = {}
        for t in AXES:
            req = {w: m for w, (tag, m) in self.raw.items() if t == tag}
            assert Counter(m.bit_count() for m in req.values()) == {3: 6, 4: 9, 6: 36, 9: 15}
            # Every possible first, second or third answer contains a pair
            # and a neighbor for either choice of which endpoint to replace.
            for m in req.values():
                assert all(sum(aligned(i, j) for j in cells(m) if j != i) >= 2
                           for i in cells(m))
            menu = [{w for w, m in req.items() if g & m == m} for g in range(F+1)]
            self.menu.append(menu)
            p = []
            for g in range(F+1):
                p.append(min((1+max(p[g ^ (1 << i)] for i in cells(req[w]))
                              for w in menu[g]), default=0))
            assert Counter(p) == {0: 247, 1: 96, 2: 81, 3: 60, 4: 27, 5: 1}
            assert all(p[g] >= p[g ^ (1 << i)] for g in range(F+1) for i in cells(g))
            for g in range(F+1):
                if p[g] == 4:
                    layers = [menu[h] for h in range(F+1) if h & g == h and p[h] == 4]
                    self.common[t, g] = set.intersection(*layers)
                    if g.bit_count() == 8:
                        assert len(layers) == 5 and len(menu[g]) == 21
                        assert sum(req[w].bit_count() > 4 for w in menu[g]) == 12
                        w, = self.common[t, g]
                        i, = cells(g ^ F)
                        assert w not in self.fav and req[w].bit_count() == 4
                        self.fav[w] = t, i
                    else:
                        assert len(layers) == 1 and len(menu[g]) == 12
            for i, j in combinations(range(9), 2):
                assert p[puncture(i) & puncture(j)] == 3+int(aligned(i, j))
        assert len(self.fav) == 27
        print('Top ten-sets, overfull, separate favorites', len(self.raw), 153, len(self.fav))

    def full(self, masks):
        return set.union(*(self.menu[t][g] for t, g in enumerate(masks)))

    def corner(self, holes, u):
        return tuple(puncture(pair[u >> i & 1]) for i, pair in enumerate(holes))

    def edge(self, holes, e):
        u, v, t = EDGES[e]
        masks = tuple(x & y for x, y in zip(self.corner(holes, u), self.corner(holes, v)))
        common = set.union(*(self.common[j, g] for j, g in enumerate(masks)))
        assert len(common) == 14 and sum(self.raw[w][0] == t for w in common) == 12
        return common


def partitions(domain=V):
    """Enumerate only the equality and inequality tests on the cube skeleton."""
    lookup = [i for i, (u, v, _) in enumerate(EDGES) if u in domain and v in domain]
    for mask in range(1 << len(lookup)):
        low = {e for j, e in enumerate(lookup) if mask >> j & 1}
        high = set(lookup)-low
        conflicts = sum(1 << i for i, (a, b) in enumerate(PARALLELS) if a in low and b in low)
        # Equality under high meets is transitive. Compute each class by
        # repeatedly replacing its values by the smaller endpoint value.
        labels = list(range(8))
        for _ in domain:
            for e in high:
                a, b, _ = EDGES[e]
                labels[a] = labels[b] = min(labels[a], labels[b])
        groups = []
        for rep in {labels[u] for u in domain}:
            us = [u for u in domain if labels[u] == rep]
            incident = [e for e in high if EDGES[e][0] in us]
            assert all(EDGES[e][1] in us for e in incident)
            groups.append((us, incident))
        yield conflicts, low, groups


BASE = ((0, 1),)*3


def test_constraints(game, domain=V):
    raw = [game.edge(BASE, e) for e in range(12)]
    corners = {u: game.full(game.corner(BASE, u)) for u in domain}
    counts = Counter()
    escape = []
    good_shapes = []
    for conflicts, low, groups in partitions(domain):
        can_low = not low or bool(set.intersection(*(raw[e] for e in low)))
        can_high = all(set.intersection(*(raw[e] for e in incident)) if incident
                       else corners[us[0]] for us, incident in groups)
        if can_high and can_low:
            escape.append(conflicts)
        if not conflicts:
            counts.update(covers=1, local_high=int(can_high), center=int(can_low),
                          joint=int(can_high and can_low))
            if can_high:
                good_shapes.append(groups)
    print('Corners', len(domain), 'edge conditions', dict(counts))
    if len(domain) == 7:
        assert counts['joint'] == 33
        return
    assert counts == dict(covers=343, local_high=4, center=219, joint=0)
    assert len(escape) == 279
    passed = [m for m in range(1 << len(PARALLELS)) if all(m & bad for bad in escape)]
    cyclic = []
    for shift in (1, 2):
        subset = 0
        for j, (ea, eb) in enumerate(PARALLELS):
            x, _, i = EDGES[ea]
            y, _, _ = EDGES[eb]
            if x ^ y == 1 << ((i+shift) % 3):
                subset |= 1 << j
        cyclic.append(subset)
    assert sorted(m for m in passed if m.bit_count() <= 6) == sorted(cyclic)
    print('Survivors without parallel tests', len(escape), 'sufficient test sets by size',
          sorted(Counter(m.bit_count() for m in passed).items()))
    return good_shapes


def tables(game, groups, holes):
    """Join on raw ten-sets across each high edge, ignoring low labels."""
    raw = [game.edge(holes, i) for i in range(12)]
    out = set()
    for shape in groups:
        lists = [set.intersection(*(raw[e] for e in incident)) for _, incident in shape]
        for choices in product(*lists):
            row = [None]*8
            for (us, _), w in zip(shape, choices):
                for u in us:
                    row[u] = w
                    assert w in game.full(game.corner(holes, u))
            out.add(tuple(row))
    assert len(out) == 36
    return out


def overlaps(game, good):
    base = tables(game, good, BASE)
    seen = Counter()
    for axis, bit in product(AXES, (0, 1)):
        # Keep the bit-side of this cube. Replace the other end, either
        # continuing the line, or turning to a different row of the square.
        for third in (2, bit+3):
            change = [list(pair) for pair in BASE]
            change[axis][1-bit] = third
            neighbor = tables(game, good, change)
            shared = [v for v in V if v >> axis & 1 == bit]
            for table in base:
                ok = [other for other in neighbor if all(other[v] == table[v] for v in shared)]
                shown = {game.fav[w] for w in table}
                assert bool(ok) == ((axis, 1-bit) not in shown)
                seen[len(ok)] += 1
    assert sum(seen.values()) == 432 and seen[0] == 144
    print('Neighbor choices per original table and specified replacement', sorted(seen.items()))


def layer(circ, addresses):
    """Evaluate the gate stream without using either published interpreter."""
    import numpy as np

    circuit, pos, neg, _ = circ
    limit = (1 << len(addresses))-1
    bundle = [int.from_bytes(np.packbits((addresses >> i) & 1, bitorder='little'), 'little')
              for i in range(27)]
    for op, a, b in zip(circuit.ops, circuit.left, circuit.right, strict=True):
        if op == 2:
            bundle.append(limit-bundle[a])
        elif op == 8:
            bundle.append(bundle[a] & bundle[b])
        elif op == 14:
            bundle.append(bundle[a] | bundle[b])
        else:
            assert op in (0, 1)
            bundle.append(limit*op)

    def read(wires):
        out = np.zeros(len(addresses), dtype=np.uint32)
        for i, wire in enumerate(wires):
            packed = bundle[wire].to_bytes((len(addresses)+7)//8, byteorder='little')
            raw = np.unpackbits(np.frombuffer(packed, dtype=np.uint8), bitorder='little')
            out += raw[:len(addresses)].astype(np.uint32) << i
        return out

    outputs = read(pos)
    assert np.array_equal(outputs ^ read(neg), np.where(outputs != 0, (1 << 18)-1, 0))
    return outputs, read(circuit.inversions)


def descent(words):
    """Optimize along additions starting at the zero mask. Save a full extremal chain."""
    best = bytearray(len(words))
    add = bytearray(len(words))
    for g in range(1, len(words)):
        answer = words[g]
        if answer:
            score, j = max((best[h]+int(answer != words[h]), i)
                           for i in cells(g) for h in [g ^ (1 << i)])
            best[g], add[g] = score, j
        else:
            add[g] = (g & -g).bit_length()-1
    route = [len(words)-1]
    while route[-1]:
        g = route[-1]
        route.append(g ^ (1 << add[g]))
    return best[-1], route


def face_prices(game):
    import numpy as np
    from contextlib import redirect_stdout
    from io import StringIO
    from check_seventeen_runs_on_three_free_hall_blocks import assemble, verified_pair

    with redirect_stdout(StringIO()):
        programmed, _ = assemble(*verified_pair())
    circuit, pos, neg, size = programmed
    n = len(circuit.ops)
    assert len(pos) == len(neg) == 18
    assert circuit.inputs == 27
    assert circuit.inversions == [i+27 for i, op in enumerate(circuit.ops) if op == 2]
    assert (size, n, len(circuit.inversions)) == (58013, 58733, 5)

    def check(x, word):
        if word == 0:
            assert not any(game.menu[t][x >> (9*t) & F] for t in AXES)
        else:
            t, m = game.raw[word]
            assert x >> (9*t) & m == m

    print('Emitted entries and shared negations', n, len(circuit.inversions))
    costs = []
    for empty in AXES:
        a, b = [i for i in AXES if i != empty]
        source = np.arange(1 << 18, dtype=np.uint32)
        addresses = ((source & F) << (9*a)) | ((source >> 9) << (9*b))
        observed = []
        for batch in np.array_split(addresses, 32):
            values, _ = layer(programmed, batch)
            observed.extend(values.tolist())
        for x, w in zip(addresses.tolist(), observed, strict=True):
            check(x, w)
        cost, route = descent(observed)
        if not empty:
            last, tail = descent(observed[::512])
            assert last == 6
        costs.append(cost)
    assert costs == [12, 12, 11]

    # The final route above is on A,B. Preload C and extend by C's own chain.
    inputs = [x | (F << 18) for x in route]+[y << 18 for y in tail[1:]]
    assert len(inputs) == 28 and all(x > y and (x ^ y).bit_count() == 1
                                    for x, y in zip(inputs, inputs[1:]))
    words, phases = layer(programmed, np.array(inputs, dtype=np.uint32))
    starts = [(int(w), int(phases[j])) for j, w in enumerate(words)
              if w != 0 and (j == 0 or words[j-1] != w)]
    assert len(starts) == len({s for _, s in starts}) == 17
    for x, w in zip(inputs, words.tolist(), strict=True):
        check(x, w)
    print('Empty face prices, gate runs, signatures', costs, len(starts),
          [s for _, s in starts])


def main():
    game = Ten()
    test_constraints(game, V[:-1])
    overlaps(game, test_constraints(game))
    face_prices(game)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    main()
