"""Four exact whole-lap orbit masses with signed literal helper corners."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random, SystemRandom

from passive_packet_perfect_sample import weighted_index
from walls_on_three_frustrated_triangle_laps import PATTERNS, class_laps, positions_by_triangle


BITS = (0, 1)


class SignedHelperLapOrbits:
    def __init__(self, order, corners, t=F(1, 1 << 256)):
        self.order = tuple(order)
        self.length = len(order)
        self.n = n = self.length//3
        if n == 0 or n % 2 or sorted(order) != list(range(3*n)) or any(m % 3 != i//n for i, m in enumerate(order)):
            raise ValueError('use three even laps visiting every triangle once per lap')
        self.corners = tuple(tuple(c) for c in corners)
        if len(self.corners) != self.length or any(c not in ((0, 0), (0, 1), (1, 0), (1, 1)) for c in self.corners):
            raise ValueError('one forbidden binary pair is needed per printed helper row')
        if isinstance(t, float) or not 0 < t <= 1:
            raise ValueError('use a positive rational homogeneous penalty at most one')
        self.t = F(t)
        self.d = (1+self.t)/2
        self.positions = positions_by_triangle(order)
        self.seams = tuple((j+1)*n-1 for j in range(3))
        self.marked = tuple(self.positions[v] for v in sorted({order[i]//3 for i in self.seams}))
        self.masks = tuple(sum(((1 << n)-1) << (n*j) for j in range(3) if phase[j]) for phase in PATTERNS)
        self.coefficients = tuple(1-a-self.corners[(i//n)*n+(i-1)%n][1] for i, (a, b) in enumerate(self.corners))
        self.unmatched = tuple(sum(c != 0 for c in self.coefficients[j*n:(j+1)*n]) for j in range(3))
        self.local = {u: self.t**2 + sum(self.t**(a+b) for a, b in combinations(u, 2))
                      for u in product(range(3), repeat=3)}

    def _bits(self, h):
        if type(h) is not int or h < 0 or h.bit_length() > self.length:
            raise ValueError('expected a packed private word in printed state order')
        data = h.to_bytes((self.length+7)//8, 'little')
        return tuple(data[i//8] >> (i%8) & 1 for i in range(self.length))

    def _pair(self, bits, i, closed):
        j = i+1-self.n if closed and i in self.seams else (i+1) % self.length
        return bits[i], bits[j]

    def _factor(self, bits, sites, groups, closed):
        corner_hits = sum(self._pair(bits, i, closed) == self.corners[i] for i in sites)
        factors = []
        for group in groups:
            pairs = [self._pair(bits, i, closed) for i in group]
            factors.append(self.local[tuple(a+1-b for a, b in pairs)])
        return self.d**corner_hits * prod(factors)

    def _deltas(self, bits):
        return tuple(sum(self.coefficients[i]*(2*bits[i]-1) for i in range(lane*self.n, (lane+1)*self.n))
                     for lane in range(3))

    def _seam_ratio(self, bits):
        return self._factor(bits, self.seams, self.marked, False) / self._factor(bits, self.seams, self.marked, True)

    def weights(self, h, *, closed=False):
        """Weights relative to the closed reference mass of h; the order is PATTERNS."""
        deltas = self._deltas(self._bits(h))
        ratios = [self.d**sum(delta*flip for delta, flip in zip(deltas, phase)) for phase in PATTERNS]
        if closed:
            return ratios
        return [r*self._seam_ratio(self._bits(h ^ mask)) for r, mask in zip(ratios, self.masks)]

    def masses(self, h, *, closed=False):
        """Absolute native masses, including core lifts, every printed pad and free helper."""
        base = self._factor(self._bits(h), range(self.length), self.positions, True)
        base *= (1 << (2*self.length+1))*self.t**(4*self.n)
        return [base*w for w in self.weights(h, closed=closed)]

    def draw(self, h, rng=None):
        rng = SystemRandom() if rng is None else rng
        return h ^ self.masks[weighted_index(self.weights(h), rng)]


def print_law(order, corners):
    from budgeted_cuts_on_euler_clause_orders import triangle_law
    from counted_boundaries_on_a_private_clause_cycle import CountedClauseCycle, CyclePacket

    law = triangle_law(order, ((0, 1),)*len(order), frustrated=range(len(order)//3))
    packets = []
    for transfer, (a, b) in zip(law.transfers, corners, strict=True):
        p = transfer.packet
        z, = p.helpers
        assert p.rows[-1] == (p.left, p.right, z)
        row = ((-1 if a else 1)*p.left, (-1 if b else 1)*p.right, z)
        packets.append(CyclePacket(p.edge, p.left, p.right, p.helpers, (*p.rows[:-1], row)))
    return CountedClauseCycle(law.core_rows, packets)


def literal_scores(model):
    """Independently sum the rows over both helper values, then all four geometric records."""
    from check_affine_xor_path_evidence import direct_loss

    t, length = model.t, model.length
    law = print_law(model.order, model.corners)
    core_sites = {v for transfer in law.transfers for v in transfer.packet.edge}
    by_edge = {}
    for row in law.core_rows:
        names = {abs(x) for x in row}
        u, v = sorted(names & core_sites)
        pad, = names - core_sites
        by_edge.setdefault((u, v, pad), []).append(row)
    assert len(by_edge) == length == len({pad for (_, _, pad) in by_edge})
    for (u, v, pad), rows in by_edge.items():
        for a, b, z in product(BITS, repeat=3):
            assert direct_loss(rows, {u: a, v: b, pad: z}) == 1-(a ^ b)
    tables = []
    den = t.denominator**6
    for transfer in law.transfers:
        p = transfer.packet
        table = {}
        for u, v, h, k in product(BITS, repeat=4):
            word = dict(zip((*p.edge, p.left, p.right), (u, v, h, k)))
            costs = [direct_loss(p.rows, word | {p.helpers[0]: z}) for z in BITS]
            b = u ^ v
            assert min(costs) == (1+b)*(h+1-k)
            weighted = den * t**(1-b) * sum(t**d for d in costs)
            assert weighted.denominator == 1
            key = b, h, k
            assert table.setdefault(key, int(weighted)) == weighted
        tables.append(table)
    # For each triangle signs and faults have distinct literal costs. We sum
    # its four legal records once at each six-bit boundary and include its pads.
    def scores(closed):
        blocks = []
        for marks in model.positions:
            sites = tuple(j for i in marks for j in (i, i+1-model.n if closed and i in model.seams else (i+1)%length))
            values = []
            for h6 in range(64):
                values.append(sum(prod(tables[i][b, (h6 >> (2*j)) & 1, (h6 >> (2*j+1)) & 1]
                                       for j, (i, b) in enumerate(zip(marks, pattern))) for pattern in PATTERNS))
            blocks.append((sites, values))
        result = []
        for h in range(1 << length):
            total = prod(table[sum(((h >> i) & 1) << j for j, i in enumerate(sites))] for sites, table in blocks)
            result.append(total)
        return result

    # The alternating planted record meets the universal lower bound even with
    # signed helper rows, by setting all their fresh helper variables to one.
    word = dict.fromkeys(law.core.variables, 0)
    by_mark = {m: i%2 for i, m in enumerate(model.order)}
    for j in range(model.n):
        word[2*j+2] = word[2*j+1] ^ by_mark[3*j]
        word[2*j+3] = word[2*j+2] ^ by_mark[3*j+1]
    for i, transfer in enumerate(law.transfers):
        p = transfer.packet
        assert word[p.edge[0]] ^ word[p.edge[1]] == i%2
        word[p.left] = 1-i%2
        word[p.helpers[0]] = 1
    assert direct_loss(law.clauses, word) == 9*model.n//2
    return scores(False), scores(True), F(1 << (length+1), den**length)


def check_model(order, corners, t, *, check_affinity=False, aligned=False):
    model = SignedHelperLapOrbits(order, corners, t)
    printed, closed, unit = literal_scores(model)
    native = raw_closed = lower_tests = 0
    first_mask = (1 << model.n)-1
    checker = sum(1 << i for i in range(1, model.n, 2))
    tol = (model.t*model.d)**6 * model.d**(model.unmatched[0]+min(model.unmatched[1:]))
    lower = tol / (1+tol)
    # For d=9/16 all closed-orbit square roots below are rational.
    if check_affinity:
        assert model.d == F(9, 16)
    affinities = [F(0), F(0)]
    flow = F(0)
    aligned_sides = 0
    for h in range(1 << len(order)):
        images = tuple(h ^ mask for mask in model.masks)
        if min(images) != h:
            continue
        masses = model.masses(h)
        base = model.masses(h, closed=True)
        assert masses == [unit*printed[x] for x in images] and base == [unit*closed[x] for x in images]
        native += len(images)
        raw_closed += len(images)
        for j, x in enumerate(images):
            side_count = ((~x ^ checker) & first_mask).bit_count()
            if 2*side_count != model.n:
                opposite = sum(masses[j ^ k] for k in (2, 3))
                assert opposite >= lower*sum(masses)
                lower_tests += 1
            if aligned and 2*side_count < model.n:
                # Closed preference is aligned with the cut. The lower basin
                # has favorable crossing odds even when its total mass is small.
                odds = model.d**(2*side_count-model.n)
                assert odds >= 1
                for k in (2, 3):
                    assert base[j ^ k] == base[j]*odds
                    assert masses[j ^ k] >= masses[j]*odds*(model.t*model.d)**6
                assert 2*sum(base[j ^ k] for k in (2, 3)) >= sum(base)
                aligned_sides += 1
            if check_affinity:
                deltas = model._deltas(model._bits(x))
                for k in (2, 3):
                    exponent = sum(d*b for d, b in zip(deltas, PATTERNS[k]))
                    ratio_root = F(3, 4)**exponent
                    assert ratio_root**2 * closed[x] == closed[x ^ model.masks[k]]
                    affinities[k-2] += closed[x]*ratio_root
        if check_affinity:
            small = sum(closed[x] for x in images if 2*((~x ^ checker) & first_mask).bit_count() < model.n)
            mass = sum(closed[x] for x in images)
            flow += F(small*(mass-small), mass)
    if check_affinity:
        assert 4*flow <= sum(affinities)
        if any(model.unmatched):
            assert min(affinities) < sum(closed)
        else:
            assert affinities == [sum(closed)]*2
    rng = Random(81)
    for _ in range(4):
        h = rng.randrange(1 << len(order))
        assert h ^ model.draw(h, rng) in model.masks
    return native, raw_closed, lower_tests, aligned_sides


def masked_helper_control(order, corners):
    """A helper pinned to one removes exactly its edge from the closed flip exponent."""
    model = SignedHelperLapOrbits(order, corners, t=F(1, 8))
    length, n = model.length, model.n
    checked = 0
    for free in (set(), {1}, set(range(0, length, 2)), set(range(length))):
        twice = []
        for i, (a, _) in enumerate(corners):
            prev = i//n*n + (i-1)%n
            twice.append((i in free)*(1-2*a) + (prev in free)*(1-2*corners[prev][1]))
        hits = [sum(((h >> i & 1), (h >> (i//n*n + (i+1)%n) & 1)) == corners[i] for i in free)
                for h in range(1 << length)]
        for h, old in enumerate(hits):
            total = [sum(twice[i]*(2*(h >> i & 1)-1) for i in range(j*n, (j+1)*n)) for j in range(3)]
            for mask, phase in zip(model.masks, PATTERNS):
                assert 2*(hits[h ^ mask]-old) == sum(c*b for c, b in zip(total, phase))
                checked += 1
    return checked


def main():
    rng = Random(147)
    order = class_laps(4, rng)
    length = len(order)
    mixed = [(rng.randrange(2), rng.randrange(2)) for _ in order]
    sparse = [(1, 1) if i in (0, 2, 10) else (0, 1) for i in range(length)]
    aligned = [((1-i%2), i%2) if i < length//3 else (0, 1) for i in range(length)]
    counts = [0, 0, 0, 0]
    signs = (((0, 0),)*length, ((0, 1),)*length, mixed, sparse, aligned)
    for corners, expected in zip(signs, ((4, 4, 4), (0, 0, 0), None, (2, 0, 1), (4, 0, 0))):
        for t in (F(1, 8), F(1, 1 << 256)):
            if expected is not None:
                assert SignedHelperLapOrbits(order, corners, t).unmatched == expected
            for i, x in enumerate(check_model(order, corners, t, check_affinity=t == F(1, 8), aligned=corners == aligned)):
                counts[i] += x
    print(f'{counts[0]} absolute printed atoms, {counts[1]} closed-lap atoms, '
          f'{counts[2]} non-tied crossing floors, {counts[3]} aligned lower-side comparisons, '
          f'5 rational Hellinger bounds, {masked_helper_control(order, mixed)} masked-helper exponents, '
          'native minimum 18 of 204')


if __name__ == '__main__':
    main()
