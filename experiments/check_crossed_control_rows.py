"""True transfer matrices and all microscopic control combinations for a signed rail pair."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random

from check_neutral_grid_faces import plus
from check_physical_gate_graph import holds
from check_uniform_neutral_grid_join import NativeRailTransfer
from check_xor_output_parity_path import small
from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, PrintedXorRing, WorkPermutation, chart_remainder
from interior_selector_marginal import IDENTITY, bridge, mul, private
from xor_output_parity_path import from_parity_clauses


BITS = (0, 1)


def permutations(rng):
    checked = 0
    for c, a in ((2, 2), (3, 5), (4, 9)):
        p = WorkPermutation(6, c, 5, a, (6*c+5)*a+5, ((2, 4), (3, 0)), (5,))
        for mode in BITS:
            assert sorted(p.original(i, mode) for i in range(p.total)) == list(range(p.total))
            for i in range(p.total):
                assert p.position(p.original(i, mode), mode) == i
                checked += 1
    ring = PrintedXorRing(4, 200000, 190)
    p = ring.layout(((0, 2), (1, 3)), ())
    for i, j in product(range(CONTROLS), repeat=2):
        start = 4*(i*CONTROLS+j)
        left, right = p.original(start), p.original(start+1)
        assert divmod(left, ring.repeats) == (i, j)
        assert divmod(right, ring.repeats) == (2*CONTROLS+j, i)
    for i in (0, 1, p.work-1, 2*p.work, p.total-3, p.demand, p.total-1,
              *(rng.randrange(p.total) for _ in range(5000))):
        for mode in BITS:
            assert p.original(p.position(i, mode), mode) == i == p.position(p.original(i, mode), mode)
            checked += 2
    assert len(ring.row(p.original(p.demand))) == 1
    small_ring = PrintedXorRing(4, 1, 1)
    original = [small_ring.row(i) for i in range(small_ring.total)]
    body = from_parity_clauses(original, 2, len(original)-1, {}).body
    assert tuple(body.parent_ids) == tuple(range(1, 6))
    assert len(body.selector_ids) == small_ring.selectors
    assert sum(g.kind == 'copy' for g in body.stage.base.groups) == 96
    return checked, CONTROLS**2, ring.total, len(original)


def native_fields():
    left = [list(map(sum, private(x))) for x in BITS]
    q = [[F(i, sum(row)) for i in row] for row in left]
    h = [[F(1, 3) if not c else sum(x*y for x, y in zip(q[c], q[d])) for d in BITS] for c in BITS]
    for c, f in product(BITS, repeat=2):
        assert h[c][f]+h[1][1]-h[c][1]-h[1][f] == GAIN*(1-c)*(1-f)
    body, flat = small(2, {})
    indexed = dict(zip(body.stage.base.letters, flat))
    rows = [indexed[0, j] for j in range(21)]
    stats = {}
    words = 0
    for phase, l, r in product(BITS, repeat=3):
        records = []
        for w in product(BITS, repeat=5):
            bits = {1: l, 2: r, 3: phase} | dict(zip(body.work_ids[0], w))
            failed = tuple(1-holds(row, bits) for row in rows)
            records.append((w[0], failed))
            words += 1
        stats[phase, l, r] = records
    # Work at rational penalties to test the absolute 24-copy conditional loss at every parent.
    checks = 0
    for lam, phase in product((F(1, 7), F(1, 2**96)), BITS):
        fields = {}
        for l, r in product(BITS, repeat=2):
            rec = [(y, f, lam**sum(f)) for y, f in stats[phase, l, r]]
            one = [sum(w for y, _, w in rec if y == s) for s in BITS]
            assert sum(one) == ((1+lam)**5 if phase else (1+lam)**4*(1+lam**2))
            suffix = (1, 0)
            for _ in range(23):
                suffix = tuple(sum(suffix[z^s]*one[s] for s in BITS) for z in BITS)
            for z in BITS:
                total = sum(w*suffix[z^y] for y, _, w in rec)
                field = tuple(sum(w*suffix[z^y]*f[j] for y, f, w in rec)/total for j in range(21))
                fields[l, r, z] = field
                checks += 21
        v = [24*sum(fields[0, 0, z]) for z in BITS]
        for l, r, z in product(BITS, repeat=3):
            assert 24*sum(fields[l, r, z]) == v[z]
        gamma = v[1]-v[0]
        for left, shared, right, x, y in product(BITS, repeat=5):
            # Dot with an all-ones matrix across the two literal control inventories.
            reward = sum(24**2 * sum(fields[left, shared, a])*sum(fields[shared, right, b])
                         for a, b in ((x, y), (1-x, 1-y)))
            assert reward == 2*v[0]*v[1]+int(x == y)*gamma**2
            checks += 1
        if lam < F(1, 7):
            assert gamma > F(1, 2)
    return words, checks


class CrossTransfer(NativeRailTransfer):
    """Leave each first-copy output pin in a separate prefix of the cyclic transfer."""
    def __init__(self, selectors):
        super().__init__(selectors)
        connector = [[v//3 for v in row] for row in bridge(1, 0)]
        self.ordinary = [mul(private(truth), connector) for truth in BITS]
        s, t = selectors
        self.buffers = self.ordinary[int(not s or t)], self.ordinary[int(s or not t)]
        self.partial = cache(self.partial_copy)

    def partial_copy(self, left, right, y):
        field = [[0]*3 for _ in range(3)]
        for gates in product(BITS, repeat=4):
            bits = {1: left, 2: right, 3: self.selectors[0]} | dict(zip(self.work_ids, (y, *gates)))
            mat = IDENTITY
            for row in self.native[1:]:
                mat = mul(mat, self.control[False, holds(row, bits)])
            field = plus(field, mat)
        return field

    def mass(self, x, y, pairs, crossed):
        syndrome = x, 1-x, y, 1-y
        total = 0
        for specific in product(BITS, repeat=4):
            prefix = IDENTITY
            for e, f in pairs:
                first, second = (self.ordinary[int(self.selectors[0] or not specific[i])] for i in (e, f))
                a, b = self.buffers
                matrices = (first, second, a, b) if crossed else (first, a, second, b)
                for _ in range(2):
                    for mat in matrices:
                        prefix = mul(prefix, mat)
            partial = [prefix, prefix]
            for e, z in enumerate(syndrome):
                nxt = []
                for right in BITS:
                    paths = []
                    for left in BITS:
                        mat = mul(partial[left], self.control[False, int(self.selectors[0] or not left)])
                        mat = mul(mat, self.partial(left, right, specific[e]))
                        mat = mul(mat, self.copy(self.selectors[1], left, right, False)[specific[e]^z])
                        paths.append(mat)
                    nxt.append(plus(*paths))
                partial = nxt
            final = plus(*(mul(partial[i], self.finish(i)) for i in BITS))
            total += sum(final[i][i] for i in range(3))
        return total


def full_transfer():
    scores = {}
    for aligned in BITS:
        pairs = ((0, 2), (1, 3)) if aligned else ((0, 3), (1, 2))
        for crossed in BITS:
            values = Counter()
            for selectors in product(BITS, repeat=2):
                physical = CrossTransfer(selectors)
                for x, y in product(BITS, repeat=2):
                    values[x, y] += physical.mass(x, y, pairs, crossed)
            scores[aligned, crossed] = F(values[0, 0]*values[1, 1], values[0, 1]*values[1, 0])
    signed = [scores[a, 1]/scores[a, 0]-1 for a in BITS]
    assert signed[0] < 0 < signed[1]
    return len(scores)*4, *(float(x) for x in signed)


def strength_checks():
    # D and alpha are illustrative source constants. The argument allows any fixed D, alpha>0.
    bounds = 0
    for d, alpha in ((8, F(1, 16)), (256, F(1, 1024)), (10**9, F(1, 10**12))):
        a, j = 200000, 190
        theta, zeta, error = chart_remainder(a, j, j)
        assert zeta < F(1, 16) and (100+12*d)*error < GAIN*theta*alpha/32
        bounds += 1
    return bounds


if __name__ == "__main__":
    rng = Random(61613)
    print("permutation inversions, cross-control pairs, full inventory and decoded rows", permutations(rng), flush=True)
    print("literal five-bit words and conditional control checks", native_fields(), flush=True)
    print("original-strength error tests", strength_checks(), flush=True)
    print("full free-parent masses and signed changes in cross odds", full_transfer(), flush=True)
