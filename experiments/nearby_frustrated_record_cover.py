"""Count and sample triangle records by covering the close frustrated pairs."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import SystemRandom

from evidenced_triangle_records import EvidencedTriangleRecords
from passive_packet_perfect_sample import coin


class NearbyFrustratedRecordCover:
    def __init__(self, law, state_fields=None, helper_fields=None, *, cover=None, fixed_records=None):
        self.law = law
        self.state_fields = dict(state_fields or {})
        self.helper_fields = dict(helper_fields or {})
        self.size = len(law.transfers) // 3
        self.fixed_records = {}
        self.fixed_records = self._pins(fixed_records)
        all_fixed = dict.fromkeys(range(self.size), 0)
        self.geometry = self._chart(all_fixed)
        remaining = sorted(self.geometry.all_frustrated - self.fixed_records.keys())
        self.conflicts = tuple((i, j) for i, j in combinations(remaining, 2)
                               if self.geometry.distances[i][j] < 4)
        if cover is None:
            chosen = set()
            for i, j in self.conflicts:
                if i not in chosen and j not in chosen:
                    chosen.update((i, j))
        else:
            chosen = set(cover)
            if any(type(i) is not int or i not in range(self.size) for i in chosen):
                raise ValueError('cover contains an invalid triangle name')
            chosen.difference_update(self.fixed_records)
            if any(i not in chosen and j not in chosen for i, j in self.conflicts):
                raise ValueError('the supplied cover misses a close pair of free frustrated records')
        self.cover = tuple(sorted(chosen))
        self.factors = {i: F(max(self.geometry.core_weights[i]), self.geometry.core_weights[i][0])
                        for i in self.cover}

    def _pins(self, pins):
        result = dict(self.fixed_records)
        for i, value in (pins or {}).items():
            if type(i) is not int or i not in range(self.size) or type(value) is not int or value not in range(4):
                raise ValueError('use valid named triangle record pins')
            if i in result and result[i] != value:
                raise ValueError('record pin conflicts with constructor pin')
            result[i] = value
        return result

    def _chart(self, pins):
        return EvidencedTriangleRecords(self.law, self.state_fields, self.helper_fields, fixed_records=pins)

    def partition_interval(self, relative_error, pins=None):
        """Sum the absolute intervals for disjoint assignments to the unpinned cover."""
        pins = self._pins(pins)
        free = tuple(i for i in self.cover if i not in pins)
        low = high = F(0)
        for values in product(range(4), repeat=len(free)):
            chart = self._chart(pins | dict(zip(free, values)))
            a, b = chart.partition_interval(relative_error)
            low += a
            high += b
        return low, high

    def _acceptance(self, base_word, candidate, envelope):
        base = self.geometry.record_mass(base_word)
        mass = self.geometry.record_mass(candidate)
        p = F(mass, base * envelope)
        if not 0 < p <= 1:
            raise ArithmeticError('candidate record exceeds the entrywise domination bound')
        return p

    def draw_records(self, rng=None, pins=None):
        """Draw the conditioned record law with uniform proposals on free cover names."""
        rng = SystemRandom() if rng is None else rng
        pins = self._pins(pins)
        free = tuple(i for i in self.cover if i not in pins)
        chart = self._chart(pins | dict.fromkeys(free, 0))
        if not free:
            return chart.draw_records(rng)
        envelope = prod(self.factors[i] for i in free)
        while True:
            base = chart.draw_records(rng)
            candidate = list(base)
            for i in free:
                candidate[i] = rng.randrange(4)
            if coin(self._acceptance(base, candidate, envelope), rng):
                return tuple(candidate)

    def draw(self, rng=None, *, pins=None):
        rng = SystemRandom() if rng is None else rng
        return self.geometry.complete_records(self.draw_records(rng, pins), rng)


def dense_promise_fixture(n, negative):
    """Fully interleaved thirteen-row visits, with a nonzero preferred record on YES."""
    from budgeted_cuts_on_euler_clause_orders import signed_types, triangle_law
    from counted_boundaries_on_a_private_clause_cycle import CountedClauseCycle
    from check_planar_cold_clause_partition import pair_rows

    order = tuple(3*j+role for role in range(3) for j in range(n))
    types = signed_types(order, True) if negative else ((0, 0),) * (3*n)
    law = triangle_law(order, types, frustrated=range(n))
    if not negative:
        # Record 011 satisfies the three preferred signs. The private all-zero
        # state word and private helpers one can pass for every retained record.
        marks = [(u, v) for j in range(n) for u, v in
                 ((2*j+1, 2*j+2), (2*j+2, 2*j+3), (2*j+3, 2*j+1))]
        rows = tuple(row for i, (u, v) in enumerate(marks)
                     for corner in (((0, 1), (1, 0)) if i % 3 == 0 else ((0, 0), (1, 1)))
                     for row in pair_rows(u, v, corner, 2*n+2+i))
        law = CountedClauseCycle(rows, [f.packet for f in law.transfers])
    return law, order


def literal_fixture(law, order, state_fields, helper_fields):
    """Count by original vertex words and literal private rows; minimize on the same fibers."""
    from collections import Counter, defaultdict

    from check_affine_xor_path_evidence import direct_loss
    from check_evidenced_triangle_records import record_of
    from planar_cold_clause_partition import COLD

    packets = [f.packet for f in law.transfers]
    vertices = sorted({v for p in packets for v in p.edge})
    core_groups = defaultdict(list)
    for row in law.core_rows:
        z, = {abs(x) for x in row} - set(vertices)
        core_groups[z].append(row)
    bits = (0, 1)
    links = []
    for p in packets:
        table = {}
        for a, b, h, k in product(bits, repeat=4):
            boundary = dict(zip((*p.edge, p.left, p.right), (a, b, h, k)))
            prices = []
            for values in product(bits, repeat=len(p.helpers)):
                hidden = dict(zip(p.helpers, values))
                w = prod(helper_fields.get(x, (1, 1))[bit] for x, bit in hidden.items())
                prices.append((direct_loss(p.rows, boundary | hidden), w))
            field = state_fields.get(p.left, (1, 1))[h]
            table[a, b, h, k] = (sum(w*COLD**d for d, w in prices)*field, min(d for d, _ in prices))
        links.append(table)

    target = Counter()
    minimum = len(law.clauses)+1
    for values in product(bits, repeat=len(vertices)):
        word = dict(zip(vertices, values))
        core_mass, core_min = 1, 0
        for z, group in core_groups.items():
            costs = [direct_loss(group, word | {z: bit}) for bit in bits]
            core_mass *= sum(COLD**d for d in costs)
            core_min += min(costs)
        total = 0
        record = record_of(law, order, word)
        for start in bits:
            trace = {start: (1, 0)}
            for p, table in zip(packets, links):
                a, b = (word[x] for x in p.edge)
                updated = {}
                for k in bits:
                    mass = sum(w*table[a, b, h, k][0] for h, (w, d) in trace.items())
                    least = min(d+table[a, b, h, k][1] for h, (w, d) in trace.items())
                    updated[k] = mass, least
                trace = updated
            closed_mass, least = trace[start]
            total += closed_mass
            minimum = min(minimum, core_min+least)
        target[record] += core_mass*total
    return target, minimum


def check_cover():
    from random import Random
    from unittest.mock import patch

    from check_evidenced_triangle_records import likelihood, record_of
    from planar_cold_clause_partition import COLD

    class CoverRNG(Random):
        def __init__(self):
            super().__init__(441)
            self.labels = iter((0, 0, 1, 2))

        def randrange(self, stop):
            return next(self.labels) if stop == 4 else super().randrange(stop)

    identities = checks = draws = 0
    results = []
    for negative in (False, True):
        law, order = dense_promise_fixture(3, negative)
        states = [p.packet.left for p in law.transfers]
        helpers = [p.packet.helpers[0] for p in law.transfers]
        sf = {states[0]: (F(7, 11), F(1, 13))}
        hf = {helpers[1]: (F(1, 2), F(3, 4)), helpers[-1]: (0, 1)}
        model = NearbyFrustratedRecordCover(law, sf, hf)
        assert model.cover == (0, 1) and len(model.conflicts) == 3
        assert set(model.factors.values()) == {COLD**-2}
        exact, minimum = literal_fixture(law, order, sf, hf)
        assert minimum == (12 if negative else 0) and len(law.clauses) == 153
        envelope = prod(model.factors.values())
        z0 = sum(w for r, w in exact.items() if r[:2] == (0, 0))
        targets = sum(exact.values())
        exposure = 4**len(model.cover) * envelope
        success = 0
        for r, w in exact.items():
            base = (0, 0, r[2])
            p = model._acceptance(base, r, envelope)
            accepted = F(exact[base], 16*z0)*p
            assert model.geometry.record_mass(r) == w and accepted == w/(z0*exposure)
            identities += 1
            success += accepted
        assert success == targets/(z0*exposure) and 1/success <= exposure
        for pins in ({}, {0: 1}, {1: 2, 2: 3}, {0: 3, 1: 2, 2: 1}):
            truth = sum(w for r, w in exact.items() if all(r[j] == v for j, v in pins.items()))
            lo, hi = model.partition_interval(F(1, 128), pins)
            assert 0 < lo <= truth <= hi <= F(129, 128)*lo
            checks += 1
        smaller = NearbyFrustratedRecordCover(law, sf, hf, cover=(1,), fixed_records={0: 2})
        assert smaller.conflicts == ((1, 2),) and smaller.cover == (1,)
        lo, hi = smaller.partition_interval(F(1, 128))
        assert 0 < lo <= sum(w for r, w in exact.items() if r[0] == 2) <= hi <= F(129, 128)*lo
        checks += 1
        try:
            NearbyFrustratedRecordCover(law, sf, hf, cover=(0,))
        except ValueError:
            pass
        else:
            raise AssertionError('an uncovered conflict was accepted')

        chances = []

        def two_outcomes(p, rng):
            chances.append(p)
            return len(chances) == 2

        # Pin the one residual site. Both proposal labels and both outcomes can
        # now be forced without waiting for a very small positive probability.
        with patch(f'{__name__}.coin', two_outcomes):
            word = model.draw(CoverRNG(), pins={2: 3})
        assert chances[0] == 1/envelope and len(chances) == 2 and 0 < chances[1] <= 1
        assert record_of(law, order, word) == (1, 2, 3) and likelihood(sf | hf, word) > 0
        pinned = model.draw(Random(93), pins={0: 2, 1: 3})
        assert record_of(law, order, pinned)[:2] == (2, 3)
        draws += 2
        results.append((len(law.clauses), minimum, model.cover))
    return identities, checks, draws, results


if __name__ == '__main__':
    print('Full-record rejection identities, native partitions, complete draws, and signed promise controls:', check_cover())
