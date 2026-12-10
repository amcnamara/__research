"""Recover the forcing order of measured quartet banks and score all native gate words."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from check_direction_basis_choices_on_original_planar_sat_words import (
    PairedChoices, acquired, different_basis, measurement, original_cost, respects,
)
from check_joint_lane_cuts_on_the_numbered_measured_sat_source import measured_factors
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_ternary_bank_prices_with_indistinguishable_pair_shadows import raw_price
from cubic_bank_prices_on_numbered_measured_sat_words import CubicMeasuredBankCut, bank_polynomial, cubic_switches
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from propagating_affine_consequences_of_measured_sat_bank_minima import MeasuredBankMinima, received_propagated_word
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


class GateFixture:
    """Only the test owns this wiring. Nonnegative input indices denote gate outputs."""

    def __init__(self, layout, gates):
        self.layout = layout
        self.gates = tuple(gates)
        m = len(gates)
        self.n = len(layout.graph)
        self.repeats = 2*self.n + 31
        self.pivots = (7*self.repeats+6)*self.n//2
        self.threshold = Fraction(45*self.pivots, 16*self.repeats)
        upper = self.threshold - 2*(m+1)
        self.t = max(t for t in range(self.n+1) if sum(layout.floor(t, opposite=False)) <= upper)
        self.floor = sum(layout.floor(self.t, opposite=False))
        padding = -((self.floor-upper)//2)
        assert 0 <= padding <= 3
        self.floor += 2*padding
        rng = Random(38142)
        shuffled = list(range(m))
        rng.shuffle(shuffled)
        self.placement = {}
        factors = []
        for j, gate in enumerate(shuffled):
            lanes = [(4*gate+k, 0) for k in range(4)]
            rng.shuffle(lanes)
            factors.append(('quartet', lanes, None, 1))
            self.placement[sorted(layout.order)[j]] = gate
        factors += [('constant', None, None, 1)] * padding
        colors = nx.coloring.greedy_color(layout.graph, strategy='saturation_largest_first')
        assert max(colors.values()) <= 2
        self.base_rows, self.copies = measured_factors(layout, factors, 4*m, self.t, colors)

    def rows(self, demands):
        native = self.layout.reader.native
        rows = list(self.base_rows)
        for gate, inputs in enumerate(self.gates):
            def append(slots, rhs):
                literals = [self.copies[j][0][0] for j in slots]
                rows.append(measurement(native, literals, rhs))
            append([4*gate+j for j in range(4)], 1)
            for (p, q), driver in zip(((2,3), (1,3)), inputs, strict=True):
                terms = [4*gate+p, 4*gate+q]
                if driver >= 0:
                    terms.append(4*driver+3)
                append(terms, (demands >> (-1-driver)) & 1 if driver < 0 else 0)
        return rows, different_basis(rows, 973861)

    def word(self, repair, demands, outputs):
        exterior = repair.repair().word
        bad = 0
        for g, inputs in enumerate(self.gates):
            a, b = [((outputs>>v)&1) if v >= 0 else ((demands>>(-1-v))&1) for v in inputs]
            mismatch = ((outputs>>g)&1) ^ (a & b)
            bad += mismatch
            for slot in range(4):
                false = int(slot == 2*a+b) ^ mismatch
                for (site, sign), offset in self.copies[4*g+slot]:
                    bit = false ^ sign ^ offset
                    exterior = (exterior & ~(1 << site)) | (bit << site)
        cost, named = repair.reader.native.complete(exterior)
        assert cost == self.floor+2*(len(self.gates)+2*bad)
        return cost, named

    def output_bits(self, word):
        mask = 0
        for g in range(len(self.gates)):
            literal, _ = self.copies[4*g+3][0]
            (name,), rhs = measurement(self.layout.reader.native, (literal,), 0)
            mask |= (word[name] ^ rhs) << g
        return mask


def actual(layout):
    fixture = GateFixture(layout, ((-1,-2), (-3,-4), (0,1)))
    native = layout.reader.native
    canonical_outputs = []
    census = Counter()
    previous = None
    for inputs in range(16):
        original, rows = fixture.rows(inputs)
        coefficient_rows = tuple(s for s, _ in rows)
        if previous is not None:
            assert coefficient_rows == previous
        previous = coefficient_rows
        repair = MeasuredNativeRepair(layout.reader, layout.pins, rows)
        try:
            CubicMeasuredBankCut(repair, max_parities=3)
        except ValueError as exc:
            assert 'three measured components' in str(exc)
        else:
            raise AssertionError('the preceding cubic bank reader accepted the fourth signature')
        kernel = MeasuredBankMinima(repair)
        optimum, returned = kernel.complete()
        assert kernel.status == 'joint minimum attained' and kernel.floor == optimum
        rounds = [{fixture.placement[kernel.locations[i][1][0]] for i in stage} for stage in kernel.rounds]
        assert rounds == [{0,1},{2}]
        assert received_propagated_word(native.printed, layout.pins, rows) == (optimum, returned)
        assert respects(returned, original) and all(returned[i] == v for i, v in layout.pins.items())
        assert original_cost(native, returned) == optimum
        actual_outputs = fixture.output_bits(returned)
        true_prices = []
        one_bad = None
        for x in range(8):
            c, word = fixture.word(repair, inputs, x)
            assert respects(word, rows)
            if x == actual_outputs ^ 4:
                one_bad = word
            true_prices.append(c)
        assert min(true_prices) == optimum and true_prices.count(optimum) == 1
        terms = bank_polynomial([((0,1,2), true_prices, 1)])
        try:
            cubic_switches(terms, 3)
        except ValueError as exc:
            assert 'both signs' in str(exc)
        else:
            raise AssertionError('the actual gate-output cost became switched submodular')
        _, canonical = native.complete(repair.repair().word)
        canonical_outputs.append(fixture.output_bits(canonical))
        for pair in ((canonical, returned), (one_bad, returned)):
            pivots, size, clauses, prices = checked_repeated_words(native, layout.ref.pinned, fixture.repeats, pair)
            assert prices == tuple(raw_price(native, w, layout.ref.pinned, fixture.repeats) for w in pair)
            assert prices[-1] == 40339 and pivots == 14345
            if pair[0] is one_bad:
                assert prices[0] == 40767
            else:
                census[prices[0]] += 1
    for u, v in product(range(16), repeat=2):
        assert canonical_outputs[u] ^ canonical_outputs[v] ^ canonical_outputs[0] == canonical_outputs[u^v]
    assert census[40339] <= 9 and all(c >= 40767 for c in census if c != 40339)
    print('full quartet sources', native.decorated, 'canonical census', sorted(census.items()),
          'one bad vs attained, pivots, names, clauses', 40767, 40339, pivots, size, clauses, flush=True)


def cycle(layout):
    fixture = GateFixture(layout, ((1,2), (2,0), (0,1)))
    original, rows = fixture.rows(0)
    repair = MeasuredNativeRepair(layout.reader, layout.pins, rows)
    solver = MeasuredBankMinima(repair)
    assert solver.complete() is None and solver.status == 'ambiguous at the affine fixed point' and not solver.rounds
    optima = []
    for x in range(8):
        cost, w = fixture.word(repair, 0, x)
        assert respects(w, original)
        if cost == solver.floor:
            optima.append((x, w))
    assert [x for x, _ in optima] == [0, 7]
    report = checked_repeated_words(layout.reader.native, layout.ref.pinned, fixture.repeats,
                                    [w for _, w in optima])
    assert report[-1] == (40339, 40339)
    print('three-gate ambiguous cycle', layout.reader.native.decorated, solver.status, report[-1], flush=True)


def affine_responses():
    for m in (1, 2, 3):
        successes = []
        count = 1 << (2*m)
        for root in range(m):
            choices = []
            for linear in range(count):
                match = sum(1 << x for x in range(count)
                            if ((linear & x).bit_count() & 1) == int((x >> (2*root)) & 3 == 3))
                choices.extend((match, ((1 << count)-1)^match))
            successes.append(choices)
        best = 0
        for table in product(*successes):
            agreement = (1 << count)-1
            for matches in table:
                agreement &= matches
            best = max(best, agreement.bit_count())
        assert best == 3**m
        print('all globally affine output maps', m, (2*count)**m, 'best success count', best, count, flush=True)


def growing_grid(decorated):
    physical, _ = triangle_rich_cubic(nx.circular_ladder_graph(3))
    packet = independent_set_print(physical, decorated, repeats=1, seed=92119+decorated)
    layout = PairedChoices(packet.native.printed)
    del packet
    side = 3
    roots = side**2
    grid = nx.convert_node_labels_to_integers(nx.grid_2d_graph(side, side))
    gates = [(-2*i-1, -2*i-2) for i in range(roots)] + list(grid.edges)
    fixture = GateFixture(layout, gates)
    demands = sum((3 if i % 3 != 2 else 1) << (2*i) for i in range(roots))
    old, rows = fixture.rows(demands)
    repair = MeasuredNativeRepair(layout.reader, layout.pins, rows)
    reader = MeasuredBankMinima(repair, max_rank=3)
    expected, answer = reader.complete()
    assert len(set(reader.forms.values())) == roots + 4*len(grid.edges)
    assert max(f.bit_length() for f in reader.forms.values()) == len(gates)
    rounds = [{fixture.placement[reader.locations[i][1][0]] for i in stage} for stage in reader.rounds]
    assert rounds == [set(range(roots)), set(range(roots, len(gates)))]
    outputs = sum(((demands >> (2*i)) & 3 == 3) << i for i in range(roots))
    for j, (u, v) in enumerate(grid.edges, start=roots):
        outputs |= ((outputs >> u) & (outputs >> v) & 1) << j
    assert fixture.output_bits(answer) == outputs and respects(answer, old)
    assert all(answer[i] == b for i, b in layout.pins.items()) and original_cost(layout.reader.native, answer) == expected
    _, affine = fixture.word(repair, demands, 0)
    _, bad = fixture.word(repair, demands, outputs ^ (1 << (len(gates)-1)))
    _, canonical = layout.reader.native.complete(repair.repair().word)
    native = layout.reader.native
    scores = []
    for pair in ((canonical, affine), (bad, answer)):
        report = checked_repeated_words(native, layout.ref.pinned, fixture.repeats, pair)
        assert report[-1] == tuple(raw_price(native, w, layout.ref.pinned, fixture.repeats) for w in pair)
        scores.extend(report[-1])
    assert 16*scores[-1] < 45*fixture.pivots <= 16*min(scores[:3])
    print('numbered three-by-three grid', decorated, 'gates, affine codimension, actual rounds', len(gates),
          3*len(grid.edges), tuple(map(len, rounds)), 'canonical, affine, one bad, exact', scores,
          'pivots, names and clauses', report[:3], flush=True)


if __name__ == '__main__':
    affine_responses()
    for decorated in (False, True):
        layout = acquired(decorated)
        actual(layout)
        cycle(layout)
        growing_grid(decorated)
