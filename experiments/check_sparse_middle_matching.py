"""Compare defect propagation, literal words, SCC transfer and physical masses."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import literal_masses, physical_fixture
from check_physical_gate_graph import body_fixture
from flat_weight_binary_path import accepts
from sparse_middle_matching import (MiddleMatching, PhysicalMiddle, chain_layers, defect_words,
                                    from_sparse_middle_clauses, support_bound, validate)
from xor_output_parity_path import ParityPath, ParityStage


def cycle(width, free=()):
    first = [((i, i+1), 6) for i in range(0, width, 2)]
    last = [((i+1, (i+2) % width), 14) for i in range(0, width, 2)]
    middle = [((i, (i+3) % width), 15 if i//2 in free else 14) for i in range(0, width, 2)]
    return first, middle, last


def random_cubic(width, rng):
    while True:
        layers = []
        for j in range(3):
            values = rng.sample(range(width), width)
            layers.append([(pair, 6 if j == 0 else rng.choice((14, 15)) if j == 1 else 14)
                           for pair in zip(values[::2], values[1::2])])
        try:
            validate(layers)
            return layers
        except ValueError:
            continue


def small_graphs(rng):
    checked = words = pinned = 0
    for width in (4, 6, 8, 10, 12, 14):
        for _ in range(40):
            layers = random_cubic(width, rng)
            model = MiddleMatching(layers)
            direct = set()
            for signs in product((0, 1), repeat=width//2):
                word = [0]*width
                for ((v, w), _), b in zip(layers[0], signs):
                    word[v], word[w] = b, 1-b
                if all(accepts(layer, word) for layer in layers):
                    direct.add(tuple(word))
                words += 1
            listed = list(defect_words(layers))
            assert len(listed) == len(direct) and set(listed) == direct
            u = model.unrestricted
            assert support_bound(width, u) <= comb(width//2+u, u)
            assert all(sum(w[0] == b for w in direct) <= support_bound(width, u) for b in (0, 1))
            for pins in ({}, {0: 0}, {0: 1}, {1: rng.randrange(2), width-1: rng.randrange(2)}):
                target = {w for w in direct if all(w[v] == b for v, b in pins.items())}
                counter = model.counter(pins)
                assert counter.total == len(target)
                assert {counter.unrank(j) for j in range(counter.total)} == target
                if target:
                    assert counter.draw(rng) in target
                pinned += 1
            checked += 1
    return checked, words, pinned


def chains(rng):
    cases = 0
    for lengths in ([1], [3], [3, 5], [2, 2, 3, 7], [600]*3, [3]*7, [5000]):
        layers = chain_layers(lengths)
        m = MiddleMatching(layers)
        assert m.width == 2*max(3, len(lengths))+6*sum(lengths)
        assert m.counter({0: 0}).total == prod(a+1 for a in lengths)
        assert m.counter({0: 1}).total == 1
        for _ in range(3):
            w = m.counter().draw(rng)
            assert sum(w) == m.width//2 and all(accepts(layer, w) for layer in layers)
        cases += 1
    assert 601**400 > 1 << 3602
    assert 3*9001 < (1 << 15) and F(15, 18000) == F(1, 1200)
    for k in range(1, 14):
        layers = cycle(8*k)
        m = MiddleMatching(layers)
        assert m.boundary == 0 and m.counter().total == 2
        assert set(defect_words(layers)) == {(0, 1)*(4*k), (1, 0)*(4*k)}
    return cases, 3602, 13


def named_rows():
    k = 6
    rows, _, parents = body_fixture(k+1, [(i, i+1) for i in range(k) for _ in range(24)], None, 1, 1, 9824)
    layers = cycle(k)
    edges = [tuple(parents[i:i+2]) for i in range(k)]
    named = [[((edges[v], edges[w]), table) for (v, w), table in layer] for layer in layers]
    path = from_sparse_middle_clauses(rows, 2, 17, named, {parents[0]: 1}, {edges[3]: 0})
    stages = list(path.stages())
    assert len(stages) == 1
    st = stages[0]
    expected = dict(zip(map(frozenset, edges), (1, 0, 1, 0, 1, 0)))
    assert {frozenset(path.path.body.parent_ids[v] for v in pair): bit
            for pair, bit in st.syndromes.items()} == expected
    assert st.pins[path.path.body.parent_ids.index(parents[0])] == 1
    return len(rows), sum(map(len, st.edge_groups)), len(stages)


def physical(rng):
    body, rows = physical_fixture()
    masses = literal_masses(body, rows)
    a = [((0, 1), 6), ((2, 3), 6)]
    c = [((1, 2), 14), ((3, 0), 14)]
    path = ParityPath(body, ParityStage(body.stage, {}, 2))
    draws = counts = 0
    for masks in product((14, 15), repeat=2):
        b = [((0, 2), masks[0]), ((1, 3), masks[1])]
        layers = a, b, c
        target = PhysicalMiddle(path, layers)
        words = set(defect_words(layers))
        total = sum(masses[sum(bit << i for i, bit in enumerate(word))] for word in words)
        lo, hi = target.count_interval(F(1, 8))
        assert lo <= total <= hi <= F(9, 8)*lo
        counts += 1
        if total == 0:
            continue
        for draw in (target.prepare_sampler(), target.prepare_uniform_proposal()):
            bits, colors = draw(rng)
            word = tuple(bits[body.work_ids[i][0]] ^ bits[body.work_ids[i+1][0]] for i in (0, 2, 4, 6))
            assert word in words
            work = tuple(tuple(bits[v] for v in names) for names in body.work_ids)
            tau = tuple(bits[v] for v in body.selector_ids)
            parents = tuple(bits[v] for v in body.parent_ids)
            assert body.stage.atom_weight(parents, (tau, work, colors)) == literal_weight(rows, body.stage.base, bits, colors)
            draws += 1
    return len(masses), counts, draws


if __name__ == "__main__":
    rng = Random(585104)
    print("simple graphs, physical words and pinned sector counts", small_graphs(rng), flush=True)
    print("chain counts, sites per unrestricted pair at the margin and zero-defect cycles", chains(rng), flush=True)
    print("renamed clauses, original output copies and clamped syndromes", named_rows(), flush=True)
    print("literal masses, count enclosures and complete samples", physical(rng), flush=True)
