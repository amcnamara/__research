"""Stream the signed Boolean printer under a true or false switch pin.

A label maps to -1 (false), +1 (true), or a signed source variable >= 2
in magnitude. A formal PCR product with opposite factors needs the
complementarity axiom even though its Boolean polynomial is already zero.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

import numpy as np

from check_signed_joint_pins_on_five_parallel_planes import formula_with_offsets
from fixed_prime_rows_for_an_arbitrary_public_sat_input import grouped_word, host


def graph():
    """Four pigeons, three holes. This small input tests only the projection."""
    s = 1
    pigeons = [tuple(range(i, i+3)) for i in range(2, 14, 3)]
    z, u, v = 18, 19, 20
    rows = [tuple(-x if b else x for x, b in zip((z, u, v), bits))
            for bits in product(range(2), repeat=3) if any(bits)]
    image = {s: 1, z: -1, u: -1, v: -1}
    expected = Counter()
    for y, (a, b, c) in enumerate(pigeons, 14):
        rows.extend([(-s, a, y), (-y, b, c), (-y, s, z), (-y, -a, z)])
        rows.extend((-x, s, z) for x in (a, b, c))
        image.update({a: a, b: b, c: c, y: -a})
        expected[-c, -b, -a] += 1
    for group in pigeons + list(zip(*pigeons)):
        for x, y in combinations(group, 2):
            rows.append((-x, -y, z))
            expected[x, y] += 1
    return rows, image, expected


class Tape:
    """Replay the names, signs and disjunction order of formula_with_offsets."""
    def __init__(self, n, seed, image):
        rng = Random(seed)
        self.count = comb(n, 3)*47
        size = 23*self.count+3
        names = rng.sample(range(1, size+1), size)

        def take():
            return names.pop()*rng.choice((-1, 1))

        # At signed list indices -j and j, store the pulled-back literal itself.
        self.on = np.zeros(2*size+1, dtype=np.int16)
        self.off = np.zeros_like(self.on)

        def bind(j, f, b):
            self.on[j], self.on[-j] = f, -f
            self.off[j], self.off[-j] = b, -b

        self.pad = [take() for _ in range(3)]
        for j in self.pad:
            bind(j, -1, -1)
        self.w = np.array([rng.randrange(13) for _ in range(self.count)])
        groups = [tuple(take() for _ in range(13)) for _ in range(self.count)]
        self.cell = np.asarray(groups, dtype=np.int32)
        self.private = np.zeros((self.count, 11, 3), dtype=np.int32)
        self.pins = []
        self.wires = Counter()
        for i, (g, h, f) in enumerate(zip(groups, self.w, grouped_word(n, image),
                                           strict=True)):
            # A reference is constant false. The grouped_word convention
            # writes the integer letter 0 at all reference sites.
            f = int(f) or -1
            h = int(h)
            a, b = g[h], g[(h+1) % 13]
            if i % 47 in range(23, 31) and i // 47 < comb(n-1, 2):
                self.pins.append(b)
            for t in g:
                bind(t, f if t == b else -f if t == a else -1,
                     1 if t == a else -1)
            order = rng.sample(g, 13)
            z = [take() for _ in range(10)]
            self.private[i, 0] = order[0], order[1], z[0]
            for j, t in enumerate(z):
                lo = j+1 < order.index(a)
                hi = j+1 < order.index(b)
                # As a function of the source bit, the wire is a two-entry
                # truth table, including when the two origins wrap.
                val = (1 if lo else -1) if lo == hi else f if hi else -f
                bind(t, val, 1 if lo else -1)
                self.wires["constant" if abs(val) == 1 else
                           "positive" if val > 0 else "negative"] += 1
                if j:
                    self.private[i, j] = -z[j-1], order[j+1], t
            self.private[i, -1] = -z[-1], order[-2], order[-1]
        assert not names and self.on[1:].all() and self.off[1:].all()
        assert image[1] == 1 and len(self.pins) == 8*comb(n-1, 2)
        assert all(self.on[j] == 1 and self.off[j] == -1 for j in self.pins)

    def stream(self, rows, centers, batch=512):
        yield "pad", np.array([[-x if a >> j & 1 else x
                                for j, x in enumerate(self.pad)] for a in range(1, 8)])
        pairs = np.asarray(list(combinations(range(13), 2)))
        for start in range(0, self.count, batch):
            sub = self.cell[start:start+batch]
            a = np.empty((len(sub), 78, 3), dtype=np.int32)
            a[:, :, :2] = -sub[:, pairs]
            a[:, :, 2] = self.pad[0]
            yield "pair", a.reshape(-1, 3)
            yield "wire", self.private[start:start+batch].reshape(-1, 3)
        # Use all 13^2 pairs and all eight forbidden errors. Record order
        # and within-tuple order are immaterial. Cross-check the exact multiset.
        u, v, error = np.array(list(product(range(13), range(13), range(3, 11))),
                                 dtype=np.int32).T
        inv = np.array([0]+[pow(i, -1, 13) for i in range(1, 13)], dtype=np.int32)
        for start in range(0, len(rows), batch):
            stop = start+batch
            R = rows[start:stop]
            ids = np.array([list(r) for r in R])
            co = np.array([list(r.values()) for r in R], dtype=np.int32)
            h = ((self.w[ids]*co).sum(axis=1)+centers[start:stop]) % 13
            x, y, z = ids.T[:, :, None]
            a, b, c = co.T[:, :, None]
            r = ((h.astype(np.int32)[:, None] + error - a*u - b*v)*inv[c]) % 13
            out = np.empty((len(R), len(u), 3), dtype=np.int32)
            out[:, :, 0] = -self.cell[x, u]
            out[:, :, 1] = -self.cell[y, v]
            out[:, :, 2] = -self.cell[z, r]
            yield "table", out.reshape(-1, 3)


def test(n, rows, image, expected, seed, compare=False):
    tape = Tape(n, seed, image)
    matrix, centers = host(n, rows)
    if compare:
        raw, planted, _ = formula_with_offsets(matrix, 13, seed, centers)
        remaining = Counter(tuple(sorted(row)) for row in raw)
        assert len(planted)*2+1 == len(tape.off)
        assert all(tape.off[i] == 2*b-1 for i, b in planted.items())
    seen, clash, live = Counter(), Counter(), Counter()
    for tag, block in tape.stream(matrix, centers):
        seen[tag] += len(block)
        if compare:
            remaining.subtract(tuple(sorted(row)) for row in block.tolist())
        # Evaluate products of the three falsifying indicators in the
        # ordinary (off) assignment, then in the formal false-pin assignment.
        a, b, c = block.T
        assert not ((tape.off[a] < 0) & (tape.off[b] < 0) & (tape.off[c] < 0)).any()
        possible = (tape.on[a] != 1) & (tape.on[b] != 1) & (tape.on[c] != 1)
        for item in (-tape.on[block[possible]]).tolist():
            factors = set(item)-{1}
            if any(-j in factors for j in factors):
                clash[tag] += 1
            else:
                assert tag == "table"
                live[tuple(sorted(factors))] += 1
    if compare:
        assert all(count == 0 for count in remaining.values())
    assert live == expected
    assert sum(seen.values()) == 197519*comb(n, 3)+7
    print("variables, raw triples, active PCR clashes, false pins", n, seen,
          clash, len(tape.pins))
    print("switch gauges, wire images, source PC degrees",
          Counter(i > 0 for i in tape.pins), tape.wires,
          Counter(len(f) for f in live.elements()))


if __name__ == "__main__":
    test(3, [(1, -2, 3)], {1: 1, 2: 2, 3: 3}, Counter(), 419, compare=True)
    test(4, [(-1, 2, 3), (-4, -2, 3)], {1: 1, 2: 2, 3: 3, 4: -2},
         Counter({(-3, -2): 1}), 947, compare=True)
    rows, image, expected = graph()
    test(len(image), rows, image, expected, 149)
