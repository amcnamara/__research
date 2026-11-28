"""Check evidenced triangle records against the original named clause assignments."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import isinf, prod
from random import Random
from unittest.mock import patch

from budgeted_cuts_on_euler_clause_orders import signed_types, triangle_law
from check_affine_xor_path_evidence import direct_loss
from evidenced_triangle_records import EvidencedTriangleRecords
from planar_cold_clause_partition import COLD


BITS = (0, 1)
PATTERNS = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))


def record_of(law, order, word):
    triangles = [[] for _ in range(len(order)//3)]
    for transfer, mark in zip(law.transfers, order):
        a, b = transfer.packet.edge
        triangles[mark//3].append(word[a] ^ word[b])
    return tuple(PATTERNS.index(tuple(pattern)) for pattern in triangles)


def likelihood(fields, word):
    return prod(pair[word[x]] for x, pair in fields.items())


def single_table(law, order):
    names = sorted({abs(v) for row in law.clauses for v in row})
    rows = []
    for bits in product(BITS, repeat=len(names)):
        word = dict(zip(names, bits))
        rows.append((bits, word, record_of(law, order, word), COLD**direct_loss(law.clauses, word)))
    return names, rows


class ChoiceRequired(Exception):
    pass


class ChoiceTape:
    """Replay one finite path in the exact categorical and fair-bit choices."""

    def __init__(self, prefix):
        self.prefix = iter(prefix)

    def choose(self, weights):
        try:
            return next(self.prefix)
        except StopIteration:
            total = sum(weights)
            if not total:
                raise AssertionError('draw requested a zero-mass conditional')
            options = tuple((i, F(w, total)) for i, w in enumerate(weights) if w)
            raise ChoiceRequired(options) from None

    def randrange(self, stop):
        assert stop == 2
        return self.choose((1, 1))


def enumerate_draw(model, names, record):
    atoms = Counter()
    pending = [((), F(1))]
    with patch('evidenced_private_cycle.weighted_index', lambda weights, rng: rng.choose(weights)):
        while pending:
            prefix, mass = pending.pop()
            try:
                word = model.draw(ChoiceTape(prefix), pins={0: record})
            except ChoiceRequired as e:
                pending.extend((prefix + (i,), mass*p) for i, p in e.args[0])
            else:
                assert set(word) == set(names)
                atoms[tuple(word[x] for x in names)] += mass
    assert sum(atoms.values()) == 1
    return atoms


def check_single():
    order = (0, 1, 2)
    law = triangle_law(order, ((0, 0),)*3)
    states = [f.packet.left for f in law.transfers]
    helpers = [f.packet.helpers[0] for f in law.transfers]
    names, rows = single_table(law, order)
    baseline = sum(w for _, _, _, w in rows)
    profiles = [
        ({states[0]: (0, 1)}, {}),
        ({states[0]: (F(4, 3), F(2, 9)), states[2]: (COLD, COLD**3)},
         {helpers[1]: (F(1, 5), F(4, 7))}),
        ({states[0]: (0, F(7, 11)), states[1]: (F(5, 8), F(1, 17))},
         {helpers[0]: (F(5, 7), 0), helpers[1]: (0, F(2, 3))}),
    ]
    compared = normalized = 0
    for i, (states_fixed, helpers_fixed) in enumerate(profiles):
        evidence = states_fixed | helpers_fixed
        model = EvidencedTriangleRecords(law, state_fields=states_fixed, helper_fields=helpers_fixed)
        exact = defaultdict(dict)
        for bits, word, records, weight in rows:
            w = weight * likelihood(evidence, word)
            if w:
                exact[records[0]][bits] = w
        masses = [sum(exact[r].values()) for r in range(4)]
        assert sum(masses) > 0
        if i == 0:
            assert sum(masses) < COLD * baseline
        for r, mass in enumerate(masses):
            assert model.record_mass((r,)) == model.record_mass({0: r}) == mass
            assert model.partition_interval(F(1, 1 << 128), pins={0: r}) == (mass, mass)
            compared += 1
        assert model.partition_interval(F(1, 1 << 128)) == (sum(masses),)*2
        if i == 2:
            for r in (0, 2):
                atoms = enumerate_draw(model, names, r)
                assert atoms == {word: w/masses[r] for word, w in exact[r].items()}
                normalized += len(atoms)
    return len(rows), compared, normalized


def two_triangle_sum(law, order, state_fields, helper_fields):
    """Sum the printed core helpers and packet helpers in disjoint, literal fibers."""
    packets = [f.packet for f in law.transfers]
    vertices = sorted({x for p in packets for x in p.edge})
    core_helpers = sorted({abs(x) for row in law.core_rows for x in row} - set(vertices))
    local = []
    evaluations = 0
    for p in packets:
        table = {}
        for a, b, h, k in product(BITS, repeat=4):
            boundary = dict(zip((*p.edge, p.left, p.right), (a, b, h, k)))
            terms = []
            for bits in product(BITS, repeat=len(p.helpers)):
                hidden = dict(zip(p.helpers, bits))
                bias = prod(helper_fields.get(x, (1, 1))[z] for x, z in hidden.items())
                terms.append(bias * COLD**direct_loss(p.rows, boundary | hidden))
                evaluations += 1
            table[a, b, h, k] = sum(terms)
        local.append(table)
    words = Counter()
    for vertices_bits in product(BITS, repeat=len(vertices)):
        word = dict(zip(vertices, vertices_bits))
        losses = Counter(direct_loss(law.core_rows, word | dict(zip(core_helpers, hidden)))
                         for hidden in product(BITS, repeat=len(core_helpers)))
        core = sum(count*COLD**k for k, count in losses.items())
        evaluations += sum(losses.values())
        record = record_of(law, order, word)
        for states in product(BITS, repeat=len(packets)):
            bias = prod(state_fields.get(p.left, (1, 1))[h] for p, h in zip(packets, states))
            if bias:
                masses = (table[word[p.edge[0]], word[p.edge[1]], states[j], states[(j+1) % len(packets)]]
                          for j, (p, table) in enumerate(zip(packets, local)))
                words[record] += core*bias*prod(masses)
    return words, evaluations


def rejected(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError('unsupported evidence passed the certificate')


def check_dense():
    rng = Random(5206)
    comparisons = conditionals = draws = evaluations = rejections = 0
    for order in ((0, 1, 2, 3, 4, 5), (0, 3, 1, 4, 2, 5)):
        law = triangle_law(order, signed_types(order, True), frustrated=(0, 1))
        states = [f.packet.left for f in law.transfers]
        helpers = [f.packet.helpers[0] for f in law.transfers]
        # Pin precisely at the changes of triangle owner, including the last to
        # first transition. Grouped visits have two resets and four free states.
        cuts = [i for i, m in enumerate(order) if order[i-1]//3 != m//3]
        fields = {states[i]: ((F(3, 7), 0) if i % 2 else (0, F(5, 9))) for i in cuts}
        fields.update({x: (F(1, 3), F(7, 5)) for x in states if x not in fields})
        hs = {helpers[0]: (F(3, 4), 0), helpers[-1]: (F(1, 2), F(3, 2))}
        rejected(lambda: EvidencedTriangleRecords(law))
        partial = dict(fields)
        partial[states[cuts[0]]] = (COLD, F(1))
        rejected(lambda: EvidencedTriangleRecords(law, state_fields=partial))
        rejections += 2
        model = EvidencedTriangleRecords(law, state_fields=fields, helper_fields=hs)
        assert model.frustrated == {0, 1} and isinf(model.distances[0][1])
        masses, checked = two_triangle_sum(law, order, fields, hs)
        evaluations += checked
        for records, expected in masses.items():
            assert model.record_mass(records) == expected
            comparisons += 1
        for i in (0, 1):
            for v in range(4):
                p = [masses[(v, b) if i == 0 else (b, v)] for b in range(4)]
                probs = tuple(m/sum(p) for m in p)
                pins = {i: v}
                assert model.conditional(1-i, pins) == probs
                assert model.partition_interval(F(1, 100), pins=pins) == (sum(p),)*2
                word = model.draw(rng, pins=pins)
                assert record_of(law, order, word)[i] == v
                assert likelihood(fields | hs, word) > 0
                assert set(word) == {abs(x) for row in law.clauses for x in row}
                draws += 1
                conditionals += 1
        lo, hi = model.partition_interval(F(1, 128))
        assert 0 < lo <= sum(masses.values()) <= hi <= F(129, 128)*lo
    return comparisons, conditionals, draws, evaluations, rejections


def check_invalid():
    order = (0, 1, 2)
    law = triangle_law(order, ((0, 0),)*3)
    packet = law.transfers[0].packet
    cases = [({packet.left: (0, 0)}, {}), ({packet.left: (1, -1)}, {}),
             ({packet.helpers[0]: (1, 0)}, {}), ({}, {packet.left: (0, 1)}),
             ({}, {packet.helpers[0]: (1, 0)})]
    for sf, hf in cases:
        rejected(lambda: EvidencedTriangleRecords(law, state_fields=sf, helper_fields=hf))
    return len(cases)


def check_euler_minima():
    import networkx as nx
    from budgeted_cuts_on_euler_clause_orders import certified_visits, order_marks
    from check_separated_frustrated_triangle_records import minimizing_word
    from separated_frustrated_triangle_records import separated_names

    visits = certified_visits(nx.random_regular_graph(6, 64, seed=64))
    selected = separated_names(visits, gap=4)
    order = order_marks(visits)
    types = signed_types(order, grouped_types=True)
    law = triangle_law(order, types, frustrated=selected)
    assert len(selected) == 8 and len(law.clauses) == 2928
    # Each false clause fixes exactly three bits of the candidate original word.
    masks = [(sum(1 << abs(v) for v in row), sum(1 << -v for v in row if v < 0))
             for row in law.clauses]
    tested = 0
    for records in product((1, 2, 3), repeat=len(selected)):
        word = minimizing_word(law, order, types, selected, records)
        bits = sum(1 << v for v, bit in word.items() if bit)
        assert sum((bits & mask) == false for mask, false in masks) == 198
        tested += 1
    return len(law.clauses), tested


if __name__ == '__main__':
    print('Literal native words, one-record masses and complete normalized microscopic atoms:', check_single())
    print('Dense reset record masses, conditional laws, full draws, literal fiber evaluations and rejected layouts:',
          check_dense())
    print('Rejected state/helper fields:', check_invalid())
    print('Gap-NO printed rows and minimizing record vectors:', check_euler_minima())
