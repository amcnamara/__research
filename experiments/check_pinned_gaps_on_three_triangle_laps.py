"""Compare separated free records with a transfer assembled from the signed clauses."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
from unittest.mock import patch

from check_affine_xor_path_evidence import direct_loss
from check_walls_on_three_frustrated_triangle_laps import layout
from four_phase_native_triangle_laps import FourPhaseLaps
from four_phase_threshold_counts import phase_counts
from separated_frustrated_triangle_records import PATTERNS


class PrintedTransfer:
    """Integrate each core pad and private helper, keeping both endpoint gauges."""

    def __init__(self, law):
        self.law = law
        packets = [f.packet for f in law.literal.transfers]
        geometry = {v for packet in packets for v in packet.edge}
        by_edge = defaultdict(list)
        for clause in law.literal.core_rows:
            edge = tuple(sorted(geometry.intersection(map(abs, clause))))
            assert len(edge) == 2
            by_edge[edge].append(clause)
        assert len(by_edge) == len(packets)
        self.inputs = 0
        self.tables = []
        self.scale = 1 << (6 * law.penalty)
        for packet in packets:
            core = by_edge[tuple(sorted(packet.edge))]
            pad, = {abs(v) for row in core for v in row} - geometry
            helper, = packet.helpers
            table = {}
            for a, b, h, k in product(range(2), repeat=4):
                known = dict(zip((*packet.edge, packet.left, packet.right), (a, b, h, k)))
                costs = [direct_loss((*core, *packet.rows), known | {pad: x, helper: z})
                         for x, z in product(range(2), repeat=2)]
                self.inputs += len(costs)
                assert min(costs) >= 0 and max(costs) <= 6
                value = sum(1 << ((6 - cost) * law.penalty) for cost in costs)
                key = a ^ b, h, k
                assert table.setdefault(key, value) == value
            self.tables.append(table)

    def edge_bits(self, record):
        return [PATTERNS[record[mark // 3]][mark % 3] ^ (i % 2)
                for i, mark in enumerate(self.law.order)]

    def fixed_record_partition(self, record, private):
        # Matrix trace over the printed cycle, including each of its three joins.
        a, b, c, d = 1, 0, 0, 1
        for i, (table, edge) in enumerate(zip(self.tables, self.edge_bits(record))):
            e, f, g, h = (table[edge, left, right] if private.get(i, left) == left else 0
                          for left, right in product(range(2), repeat=2))
            a, b, c, d = a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h
        # There are two signed geometric words for every legal edge word.
        return F(2 * (a + d), self.scale ** self.law.length)

    def fiber_masses(self, records, private):
        free = sorted(set(range(self.law.n)) - records.keys())
        return {bits: self.fixed_record_partition(records | dict(zip(free, bits)), private)
                for bits in product(range(4), repeat=len(free))}

    def check_draw(self, word, records, private):
        law = self.law
        assert set(word) == {abs(v) for row in law.literal.clauses for v in row}
        assert set(word.values()) <= {0, 1}
        packets = [f.packet for f in law.literal.transfers]
        edges = [word[p.edge[0]] ^ word[p.edge[1]] for p in packets]
        states = [word[p.left] for p in packets]
        decoded = [PATTERNS.index(tuple(edges[i] ^ (i % 2) for i in slots))
                   for slots in law.positions]
        assert all(decoded[v] == record for v, record in records.items())
        assert all(states[i] == bit for i, bit in private.items())
        helper_coin = F(1, 1 << (law.length + 1))  # fair first vertex and core pads
        fiber = 2
        for i, (packet, table) in enumerate(zip(packets, self.tables)):
            left, right = states[i], states[(i+1) % law.length]
            assert word[packet.right] == right
            fiber *= table[edges[i], left, right]
            if (left, right) == law.helper_corners[i]:
                helper_coin *= law.t ** (1-word[packet.helpers[0]]) / (1+law.t)
            else:
                helper_coin /= 2
        micro = law.t ** direct_loss(law.literal.clauses, word)
        assert F(fiber, self.scale ** law.length) * helper_coin == micro


def signed_corners(order, frame):
    if frame == 0:
        return ((0, 0),) * len(order)
    if frame == 1:
        # Cross all three printed lap seams in different signed corners.
        corners = [(0, 0)] * len(order)
        n = len(order) // 3
        for j, value in enumerate(((1, 0), (1, 1), (0, 1)), 1):
            corners[j*n-1] = value
        return tuple(corners)
    rng = Random(230985 + len(order))
    private_gauge = [rng.randrange(2) for _ in order]
    return tuple((private_gauge[i] ^ (i % 2), private_gauge[(i+1) % len(order)] ^ (i % 3 == 0))
                 for i in range(len(order)))


def cyclic_gaps(law, free):
    slots = [i for i, mark in enumerate(law.order) if mark // 3 in free]
    return tuple(b-a for a, b in zip(slots, slots[1:] + [slots[0] + law.length])) if slots else ()


class MarkTape(Random):
    """Give a positive-width rank for each prescribed choice, then ordinary coins."""

    def __init__(self, prefix):
        super().__init__(130917)
        self.prefix = iter(prefix)

    def randrange(self, stop):
        rank = next(self.prefix, None)
        if rank is None:
            return super().randrange(stop)
        assert 0 <= rank < stop
        return rank


def check_marked_loops(model, exact, masses):
    weights, = model.weights
    total = sum(weights)
    assert len(model.gaps) == 3 and any(gap[4] for gap in model.gaps)
    assert all(u == v == 0 for u, _, v, _, _, _ in model.gaps)
    factors = []
    for label in range(len(weights)):
        row = []
        for _, i, _, j, flip, excess in model.gaps:
            left, right = (label >> i) & 1, (label >> j) & 1
            row.append(excess[left] if left == right ^ flip else F(0))
        factors.append(row)
    counts = dict(subsets=0, accepted=0, rejected=0, native_words=0)
    coef_sum = 0
    for size in range(4):
        for support in combinations(range(3), size):
            component = frozenset(support)
            residual = [prod(row[i] for i in support) for row in factors]
            expect = F(sum(w*d for w, d in zip(weights, residual)), total)
            assert expect == model.activity(component)
            coef_sum += expect
            counts['subsets'] += 1
            if not support:
                continue
            # Each fixture label represents an aggregated interval of exactly
            # its integer weight, so this tape names an attainable proposal.
            good = next(l for l, (w, d) in enumerate(zip(weights, residual)) if w and d)
            bad = next(l for l, (w, d) in enumerate(zip(weights, residual)) if w and not d)
            def tape_for(label):
                return MarkTape([sum(weights[:label]), *([0] * size)])
            assert model._marked(component, tape_for(good)) == {0: good}
            assert model._marked(component, tape_for(bad)) is None
            counts['accepted'] += 1
            counts['rejected'] += 1
            if size == 3:
                # Force the occupied component. The production decoder
                # must retain its sampled geometric label through reconstruction.
                with patch.object(model.gas, 'sample', return_value=(component,)):
                    word = model.draw(tape_for(good))
                exact.check_draw(word, model.records | {model.free[0]: good // 64}, model.private)
                counts['native_words'] += 1
    assert model.scale * coef_sum == sum(masses.values())
    for record in range(4):
        corrected = sum(w*prod(1+d for d in row) for w, row in
                        zip(weights[64*record:64*(record+1)], factors[64*record:64*(record+1)]))
        assert model.scale * corrected / total == masses[record,]
    return counts


def check_regression():
    from pinned_gaps_on_three_triangle_laps import SeparatedFreeRecords

    rng = Random(230986)
    results = dict(literal_inputs=0, private_transfers=0, threshold_comparisons=0,
                   intervals=0, signed_draws=0, conditional_parts=0, free_minors=0, fixed_minors=0)
    for n, seed, free in ((4, 73, ()), (8, 280, (6,)), (12, 0, (1, 5))):
        order = layout(n, seed)
        for frame in (0, 1, 2):
            law = FourPhaseLaps(order, helper_corners=signed_corners(order, frame))
            exact = PrintedTransfer(law)
            results['literal_inputs'] += exact.inputs
            gaps = cyclic_gaps(law, free)
            assert not gaps or min(gaps) == 5
            if len(free) == 2:
                assert gaps[-1] == 5
            length = law.length
            base = {v: (v + frame + v // 3) % 4 for v in range(n) if v not in free}
            if n == 12 and frame == 0:
                # These records give zero edge bits at every pinned site. All
                # four intermediate buffer slots then retain private fluctuations.
                base = {v: v % 4 for v in base}
            joins = {j: (j//n + j) % 2 for j in (0, n-1, n, 2*n-1, 2*n, length-1)}
            for label, private in [('none', {}), ('scattered', joins | {i: i%2 for i in range(2, length, 7)}),
                                   ('complete', {i: (i//2 + frame) % 2 for i in range(length)})]:
                model = (SeparatedFreeRecords(law, base) if label == 'none'
                         else SeparatedFreeRecords(law, base, private=private))
                masses = exact.fiber_masses(base, private)
                expected = sum(masses.values())
                results['private_transfers'] += len(masses)
                if n == 8 and frame == 2 and label == 'none':
                    results['marked_loops'] = check_marked_loops(model, exact, masses)
                if len(free) == 2 and label in ('none', 'complete'):
                    # The same two free records interact through a fluctuating private
                    # cycle, and are independent when its entire word is fixed.
                    pairs = tuple(combinations(range(4), 2))
                    for (a, b), (u, v) in product(pairs, repeat=2):
                        singular = masses[a, u]*masses[b, v] == masses[a, v]*masses[b, u]
                        assert singular == (label == 'complete')
                        results['fixed_minors' if singular else 'free_minors'] += 1
                    if frame == 0 and label == 'none':
                        determinant = abs(masses[0, 0]*masses[3, 2] - masses[0, 2]*masses[3, 0])
                        assert expected**2 / 65536 < determinant < expected**2 / 32768
                phase_total = sum(phase_counts(law, records=base, private=private).values())
                assert expected == F(phase_total, law.integer_scale) * law.unit
                results['threshold_comparisons'] += 1
                epsilon = F(1, 1 << 20) if n == 12 and frame == 0 and label == 'none' else F(1, 64)
                lo, hi = model.partition_interval(epsilon)
                assert 0 < lo <= expected <= hi <= (1+epsilon)*lo
                results['intervals'] += 1
                if label != 'complete' or n == 4:
                    exact.check_draw(model.draw(rng), base, private)
                    results['signed_draws'] += 1
                if n == 12 and frame == 2 and label == 'scattered':
                    for a in range(4):
                        pinned = SeparatedFreeRecords(law, base | {free[0]: a}, private=private)
                        lo, hi = pinned.partition_interval(F(1, 128))
                        part = sum(mass for bits, mass in masses.items() if bits[0] == a)
                        assert 0 < lo <= part <= hi <= F(129, 128)*lo
                        results['conditional_parts'] += 1
    return results


if __name__ == '__main__':
    print('Separated free-record and native signed-word controls', check_regression())
