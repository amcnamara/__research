"""Literal switches, geometric mass envelopes, physical chart races and exact sector counts."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import literal_masses, physical_fixture
from check_physical_gate_graph import body_fixture
from check_sparse_middle_matching import cycle
from check_uniform_neutral_grid_join import NativeRailTransfer, original_strengths
from flat_weight_binary_path import accepts
from passive_packet_perfect_sample import weighted_index
from physical_bias_on_sparse_matching_chains import (GeometricChains, from_marked_chain_clauses,
                                                      named_indices, physical_word, prepare_physical_draw)
from sparse_middle_matching import MiddleMatching, PhysicalMiddle, chain_layers
from xor_output_parity_path import ParityStage


def mask(word):
    return sum(b << i for i, b in enumerate(word))


def two_orientations():
    results = []
    for width in (8, 16):
        ends = MiddleMatching(cycle(width)).counter()
        assert ends.total == 2
        for orientation in (0, 1):
            marks = set(range(orientation, width, 2))
            start = sum(1 << i for i in range(width) if i not in marks)
            words = [start ^ ((1 << j)-1) for j in range(0, width+1, 8)]
            assert {words[0], words[-1]} == {mask(ends.unrank(i)) for i in (0, 1)}
            totals = [0]*len(words)
            for selectors in product((0, 1), repeat=2):
                native = NativeRailTransfer(selectors)
                for j, word in enumerate(words):
                    totals[j] += native.mass(word, width, marks)
            for a, b in zip(totals, totals[1:]):
                assert 110*(a+b) < (b-a)*10**15 < 119*(a+b)
                results.append(float(F(b-a, a+b)))
    return len(results), min(results), max(results)


def literal_chains():
    lengths = (2, 1)
    layers = chain_layers(lengths, repeats=4)
    width = 2*len(layers[0])
    marks = set(range(2*max(3, len(lengths))+1, width, 2))
    labels = [None, *product(*(range(n+1) for n in lengths))]
    words = [physical_word(lengths, x) for x in labels]
    assert all(accepts(layer, w) for layer in layers for w in words)
    assert len(set(words)) == MiddleMatching(layers).counter().total
    totals = Counter()
    for selectors in product((0, 1), repeat=2):
        native = NativeRailTransfer(selectors)
        for label, word in zip(labels, words):
            totals[label] += native.mass(mask(word), width, marks)
    comparisons = 0
    h = 1-F(1, 10**15)
    for d in labels[1:]:
        for j, v in enumerate(d):
            if v:
                closer = tuple(x-int(i == j) for i, x in enumerate(d))
                assert totals[d] <= h*totals[closer]
                comparisons += 1
    total = sum(totals.values())
    moment = F(len(totals)*sum(w*w for w in totals.values()), total*total)
    assert moment > 1 and moment >= F(len(totals), 4)*(1-h)**(2*len(lengths))
    return width, len(totals), comparisons, float(moment-1)


def envelope_checks(rng):
    lengths = (6, 5, 8)
    h = F(1, 3)
    law = GeometricChains(lengths, h)
    masses = {None: F(3, 2)}
    for label in product(*(range(n+1) for n in lengths)):
        masses[label] = h**sum(label)/(1+label[0]*label[1]+label[-1])
    total = sum(masses.values())
    assert law.product_mass == sum(h**sum(label) for label in masses if label is not None)
    accepted = {}
    for label, value in masses.items():
        if label is None:
            proposal = masses[None]
            acceptance = F(1, 4)
        else:
            cap = masses[law.peak]*h**sum(label)
            proposal = cap
            p = value/(value+4*cap)
            assert p <= F(1, 5)
            acceptance = p/(1-p)
        accepted[label] = proposal*acceptance
    assert {label: v/sum(accepted.values()) for label, v in accepted.items()} == {
        label: v/total for label, v in masses.items()}
    calls = []
    def selector(choices):
        weights = [coefficient*masses[label] for label, coefficient in choices]
        calls.append(1)
        return lambda rng: choices[weighted_index(weights, rng)][0]
    draw = law.prepare_label_sampler(selector)
    seen = Counter(draw(rng) for _ in range(256))
    assert None in seen and law.peak in seen and len(seen) >= 6
    assert abs(F(seen[None], 256)-masses[None]/total) < F(1, 8)
    for epsilon in (F(1), F(1, 8), F(1, 1024)):
        left, right = law.count_interval(epsilon, lambda d, eta: (masses[d]/(1+eta), masses[d]))
        assert left <= total <= right <= (1+epsilon)*left
    large = GeometricChains((1000,)*4, F(1, 8))
    cutoff = large.cutoff(F(1, 64))
    assert cutoff < 20
    listed = list(large.labels_through(cutoff))
    full = prod(sum(row) for row in large.weights)
    assert 0 <= full-sum(large.h**sum(d) for d in listed) <= F(1, 64)
    return len(masses), len(calls), cutoff, len(listed)


def printed_layout():
    lengths = (1,)
    width = len(physical_word(lengths, None))
    rows, _, parents = body_fixture(width+1, [(i, i+1) for i in range(width) for _ in range(24)], None, 2, 2, 8142)
    edges = tuple(zip(parents, parents[1:]))
    permutation, demand, target = from_marked_chain_clauses(rows, 2, edges, lengths, 2)
    assert isinstance(target, PhysicalMiddle) and sorted(permutation) == list(range(len(rows)))
    assert len(rows[permutation[demand]]) == 1
    st = target.path.stage
    order = named_indices(target.path, edges)
    labels = [st.base.letters[i] for i in range(len(permutation))]
    switched = Counter(key for i, key in enumerate(labels) if key == labels[i-1] and st.base.groups[key[0]].kind == "copy")
    marked = set(range(7, width, 2))
    groups = {g for i in marked for g in st.edge_groups[order[i]]}
    assert switched == Counter({(g, j): 1 for g in groups for j in range(21)})
    assert sum(1 for _ in target.stages()) == 3
    return len(rows), len(switched)


def physical_coins(rng):
    body, rows = physical_fixture()
    masses = literal_masses(body, rows)
    ids = sorted(range(16), key=masses.__getitem__)
    settings = {(0,): ids[-1], (1,): ids[0], None: ids[7]}
    h = F((1 << 192)-1, 1 << 192)
    assert masses[ids[0]] < h*masses[ids[-1]]
    law = GeometricChains((1,), h)
    stages = {label: ParityStage(body.stage, {(i, i+1): w >> i & 1 for i in range(4)}, 2)
              for label, w in settings.items()}
    draw = prepare_physical_draw(law, stages.__getitem__, body)
    for _ in range(3):
        bits, colors = draw(rng)
        p = tuple(bits[v] for v in body.parent_ids)
        tau = tuple(bits[v] for v in body.selector_ids)
        work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
        w = mask(tuple(work[i][0] ^ work[i+1][0] for i in range(0, 8, 2)))
        assert w in settings.values()
        assert body.stage.atom_weight(p, (tau, work, colors)) == literal_weight(rows, body.stage.base, bits, colors)
    return len(stages), 3


if __name__ == "__main__":
    rng = Random(918421)
    print("fixed original strength inequalities", original_strengths(), flush=True)
    print("eight-edge changes and smallest/largest normalized literal bias", two_orientations(), flush=True)
    print("chain sites, literal masses, neighboring ratios and excess moment", literal_chains(), flush=True)
    print("priced labels, race preparations, cutoff and retained labels", envelope_checks(rng), flush=True)
    print("permuted physical clauses and grouped repeat pairs", printed_layout(), flush=True)
    print("actual chart-raced labels and completed microscopic draws", physical_coins(rng), flush=True)
