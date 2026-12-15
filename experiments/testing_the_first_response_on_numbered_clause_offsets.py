"""Independent sign reading and a one-offset boundary of the two-reply promise.

Public and Layout are used to print the two inputs. No decoder, classification,
public-probe mask or private-word routine of either implementation is called.
"""

from itertools import combinations, product

from forced_public_choices_in_two_activation_halves import Layout
from visible_clauses_on_two_fixed_demand_matrices import Public


class Reader:
    def __init__(self, p):
        n = self.n = p.n
        self.triples = list(combinations(range(n), 3))
        self.index = {abc: 8*j for j, abc in enumerate(self.triples)}
        self.count = 8*len(self.triples)
        self.end = n+self.count
        self.fixed5 = tuple((6-3*(i % 8).bit_count()) % 5 for i in range(self.count))
        self.positive = sum(1 << i for i in self.index.values())
        self.root = sum(1 << i for t, i in self.index.items() if t[0] == 0)
        for row, q in ((p.left[3], 3), (p.left[5], 5)):
            assert len(row) == n*13+self.count
            for i, key in enumerate(self.triples):
                for j in range(8):
                    k = 8*i+j
                    expected = {13*t: 1 if j & (4 >> r) else q-1
                                for r, t in enumerate(key)}
                    expected[13*n+k] = 1
                    assert row[n+k] == expected

    def physical(self, p, active):
        # Same wire of each body on both trials. Infer ternary activation
        # without the quinary vector, and cross-check all quinary residues.
        bit = []
        for b in (0, 1):
            t = p.trial(active, 0, b)
            assert t[3][0] == t[5][0] == 1+b
            assert t[5][self.n:self.end] == self.fixed5
            ternary = t[3][self.n:self.end]
            assert set(ternary) <= {0, 1}
            bit.append(sum((1-u) << j for j, u in enumerate(ternary)))
            for q in (3, 5):
                assert t[q][1:self.n] == ((-4) % q,)*(self.n-1)
                assert t[q][self.end:] == tuple((2-i) % q for i in range(3, 15))*self.n
        assert bit[0] == bit[1] == active
        return bit[0]

    def read(self, mask):
        if (mask & 255).bit_count() % 2:
            return (mask & 240).bit_count() % 2
        return (mask & self.positive).bit_count() % 2

    def fixed(self, mask):
        first = (mask & 15).bit_count() % 2
        second = (mask & self.root).bit_count() % 2
        if self.root.bit_count() % 2 == 0:
            second ^= (mask & 255).bit_count() % 2
        return int(first == 0 and second == 1)

    @staticmethod
    def pattern(w, scope):
        i, j, k = scope
        return 4*(w >> i & 1)+2*(w >> j & 1)+(w >> k & 1)

    def models(self, mask):
        # For each required slot test the actual forbidden assignment.
        blocked = []
        while mask:
            i = (mask & -mask).bit_length()-1
            blocked.append((self.triples[i//8], i % 8))
            mask &= mask-1
        return [w for w in range(1 << self.n) if all(
            self.pattern(w, t) != j for t, j in blocked)]

    def plant(self, w, mapping):
        scopes = ((1, 2, 6), (3, 4, 7), (1, 3, 5), (2, 4, 5), (0, 6, 7))
        out = 0
        for abc in scopes:
            key = tuple(sorted(mapping[j] for j in abc))
            # Columns 0,3,5,6 have even weight, the other four are odd.
            forbidden = 105 if sum(w >> i & 1 for i in abc) % 2 else 150
            out |= forbidden << self.index[key]
        return out


def hull(points):
    """Membership in the affine hull, in the original activation space."""
    base = points[0]
    pivots = {}

    def remainder(t):
        x = t ^ base
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        return x
    for p in points:
        y = remainder(p)
        if y:
            pivots[y.bit_length()] = y
    return lambda p: not remainder(p)


def check_decoders(sets):
    # A balanced truth table is affine. For a singleton response class all
    # of its affine hull has to give that same pair of replies.
    pair = hull(sets[0]), hull(sets[1])
    hits = [sum(pair[b](x) for x in sets[b ^ 1]) for b in range(2)]
    assert hits == [128, 128]
    for b in range(2):
        assert all(pair[b](x) for x in sets[b ^ 1][-128:])
    for rule in range(16):
        ones = rule.bit_count()
        if ones in (0, 4):
            assert all(sets)
        elif ones == 2:
            assert all((rule >> i & 1) ^ (rule >> j & 1) ^ (rule & 1)
                       == (rule >> (i ^ j) & 1) for i, j in product(range(4), repeat=2))
            assert hits[0]
        else:
            assert hits[int(ones == 1)]
    return hits


def shortcut(n, mapping):
    p = Public(n)
    r = Reader(p)
    sets = [[], []]
    for w in range(1 << n):
        absent = sum(1 << (i+r.pattern(w, t)) for t, i in r.index.items())
        a = r.physical(p, ((1 << r.count)-1) ^ absent)
        assert r.read(a) == r.fixed(a) == w % 2
        sets[w % 2].append(a)
    zero = 0
    for w in range(256):
        a = r.physical(p, r.plant(w, mapping))
        assert r.read(a) == w % 2
        if w < 2:
            assert r.fixed(a) == w
        assert {x % 2 for x in r.models(a)} == {w % 2}
        sets[w % 2].append(a)
        zero += r.fixed(a) != w % 2
    assert zero == 128
    hits = check_decoders(sets)
    print("n", n, "maximal", 1 << n, "switched 256, opposite hull hits", hits)
    for w in (0, 1):
        x = r.plant(w, mapping)
        for t, j in r.index.items():
            if t[0] == 0 or (x >> j & 255):
                continue
            bad = r.physical(p, x | (1 << j))
            if r.models(bad):
                assert r.read(bad) != w and {y % 2 for y in r.models(bad)} == {w}
                print("off promise", w, tuple(v+1 for v in t),
                      "zero-based physical offset", n+j, "survivors", len(r.models(bad)))
                break
        else:
            raise AssertionError("no live one-slot edit")


def paired_banks():
    # Read each raw private coordinate independently, then use disjointness
    # of the coordinates to evaluate the two halves by Cartesian product.
    p, layout = Public(15), Layout(15, 0)
    r = Reader(p)
    full = [[255, 255], [255, 255]]
    fixed = r.physical(p, layout.assemble(p, full))
    models = r.models(fixed)
    assert len(models) == 16
    offsets = {}
    for side, b, j in product(range(2), range(2), range(8)):
        block = [v.copy() for v in full]
        block[side][b] ^= 1 << j
        changed = r.physical(p, layout.assemble(p, block))
        i = 1+8*side+2*b+(j//4)
        triple = tuple(sorted((i, 5+(j//2 % 2), 7+j%2)))
        address = r.index[triple]+7
        assert changed ^ fixed == 1 << address and not fixed >> address & 1
        offsets[side, b, j] = address
        hit = [w for w in models if r.pattern(w, triple) == 7]
        assert len(hit) == 1 and hit[0] % 2 == b
    assert len(set(offsets.values())) == 32
    classes = {}
    for w in models:
        cells = [(side, b, j) for (side, b, j), addr in offsets.items()
                 if r.pattern(w, r.triples[addr//8]) == 7]
        assert len(cells) == 2 and cells[0][1:] == cells[1][1:]
        classes[cells[0][1:]] = w
    assert len(classes) == 16
    print("core positions", fixed.bit_count(), "paired offsets", len(offsets))
    return r, fixed, offsets


if __name__ == "__main__":
    shortcut(8, range(8))
    shortcut(9, (0, 4, 3, 8, 6, 5, 1, 2))
    paired_banks()
