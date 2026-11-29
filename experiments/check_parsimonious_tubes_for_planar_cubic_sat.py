"""Independent boundary optimization, solver, geometric and literal checks for both tube types."""

from collections import Counter
from itertools import product
from math import prod
from random import Random

import networkx as nx
import z3

from certified_phases_of_unrefined_planar_cubic_sat import PhaseKernel
from check_curvature_forests_for_refined_exact_one_loss import numbered_loss
from check_planar_faces_of_projective_exact_cover import direct_covers, subdivided_octahedron
from check_recovering_cubic_sat_words_from_independent_clause_tables import joined_prisms
from curvature_forests_for_refined_exact_one_loss import PlanePhase
from parsimonious_tubes_for_planar_cubic_sat import (
    ClauseTubes, PaddedSource, TwoPhaseWire, force_zero_fixture, loss, open_at, square_count,
)

TRIPLES = tuple(product(range(2), repeat=3))


def clause_controls():
    counts = Counter()
    state = {v: (int(sum(v) != 1), 1) for v in TRIPLES}
    for length in range(1, 161):
        next_state = {}
        for u in TRIPLES:
            options = [(loss_cost+sum(u[i]+sum(v)-v[i] != 1 for i in range(3)), ways)
                       for v, (loss_cost, ways) in state.items()]
            minimum = min(val for val, _ in options)
            ways = sum(count for val, count in options if val == minimum)
            assert minimum == int(sum(u) != 1) and (minimum or ways == 1)
            next_state[u] = minimum, ways
            counts['optimized ring boundaries'] += 1
            if length <= 3:
                # A one-row fragment uses three independently named exterior bits.
                seen = Counter()
                for trail in product(TRIPLES, repeat=length):
                    old = u
                    cost = 0
                    for new in trail:
                        cost += sum(old[i]+sum(new)-new[i] != 1 for i in range(3))
                        old = new
                    seen[cost+int(sum(old) != 1)] += 1
                assert (min(seen), seen[min(seen)]) == (minimum, ways)
                counts['enumerated open ring assignments'] += sum(seen.values())
        state = next_state
    return counts


def graph_of(rows):
    n = len(rows)
    return nx.Graph((abs(v), n+1+j) for j, row in enumerate(rows) for v in row)


def assertions(rows, xs):
    return [z3.PbEq([(xs[abs(v)-1] if v > 0 else z3.Not(xs[-v-1]), 1)
                      for v in row], 1) for row in rows]


def wire_controls():
    counts = Counter()
    pin, unique = force_zero_fixture()
    assert direct_covers(pin) == {sum(b << i for i, b in enumerate(unique))}
    counts['enumerated force-zero words'] += 1 << len(pin)
    for length in (1, 2, 3, 7, 18, 51):
        wire = TwoPhaseWire(length)
        n = len(wire.rows)
        assert n == 3*length+18 and square_count(wire.rows) == 14
        assert sum(x != y for x, y in zip(*wire.words)) == 2*length+4
        opened = open_at(wire.rows, *wire.edge, n+1)
        assert square_count(opened) == 13
        xs = [z3.Bool(f'x{i}') for i in range(n+1)]
        eqs = assertions(opened, xs)
        for incoming, outgoing in product(range(2), repeat=2):
            word = wire.words[outgoing]+(incoming,)
            assert loss(opened, word) == int(incoming != outgoing)
            solver = z3.Solver()
            solver.add(*eqs, xs[-1] == bool(incoming), xs[wire.output-1] == bool(outgoing))
            if incoming == outgoing:
                assert solver.check() == z3.sat
                model = solver.model()
                assert tuple(int(z3.is_true(model.eval(x))) for x in xs) == word
                solver.add(z3.Or(*(x != bool(b) for x, b in zip(xs, word))))
            assert solver.check() == z3.unsat
            counts['independent closed or open SMT boundaries'] += 1
            counts['explicit minimizing bit positions'] += n+1
    wire = TwoPhaseWire(1)
    step = len(wire.rows)
    for r in (1, 2, 3, 6, 11):
        cycle = []
        for j in range(r):
            prev = ((j-1) % r)*step+wire.output
            cycle.extend(open_at(wire.rows, *wire.edge, prev, j*step))
        shape = PhaseKernel(cycle)
        assert shape.solve()[0] == 2
        graph = graph_of(cycle)
        ends = ((r-1)*step+wire.output, len(cycle)+1+wire.edge[0])
        graph.remove_edge(*ends)
        dist = nx.shortest_path_length(graph, *ends)
        assert dist == 4*r-1 and max(6, dist+1) <= shape.squares <= 14*r
        counts['series distances and face bounds'] += 1
    return counts


def scramble(rows, rng):
    labels = rng.sample(range(1, len(rows)+1), len(rows))
    flips = [rng.randrange(2) for _ in rows]
    mapped = [tuple(labels[abs(x)-1] * (-1 if (x < 0) ^ flips[abs(x)-1] else 1)
                    for x in rng.sample(row, 3)) for row in rows]
    rng.shuffle(mapped)
    return mapped, labels, flips


def sources():
    a = tuple(subdivided_octahedron(1))
    b = tuple(tuple(v+1 for v in row) for row in joined_prisms(1))
    c = ((-a[0][0], *a[0][1:]), *a[1:])
    d = tuple(tuple(v+1 for v in row) for row in joined_prisms(2))
    return a, b, c, d


def complete_sources():
    counts = Counter()
    rng = Random(62752)
    for idx, old in enumerate(sources()):
        m = len(old)
        native_words = [tuple((w >> j) & 1 for j in range(m)) for w in direct_covers(old)]
        old_faces = Counter(map(len, PhaseKernel(old).plane.faces))
        for length in (1, 3, 12):
            capped = ClauseTubes(old, length)
            models = [capped]
            if length in (1, 3):
                wire = TwoPhaseWire(length)
                models.append(PaddedSource(old, wire, [(0, 0)]))
                if length == 1 and m <= 6:
                    models.append(PaddedSource(old, wire))
            for model in models:
                received, labels, flips = scramble(model.rows, rng)
                kernel = PhaseKernel(received)
                value, witness, _ = kernel.solve(witness=True)
                assert value == len(native_words)
                encoded = [model.extend(w) for w in native_words]
                if value:
                    inverse = tuple(witness[v-1] ^ f for v, f in zip(labels, flips))
                    assert inverse in encoded and loss(received, witness) == 0
                if model is capped:
                    assert square_count(received) == 3*m and kernel.squares == 3*m
                    assert len(received) == (3*length+1)*m
                    if idx < 3:  # The cube and prism are 3-connected, so the face counts are intrinsic.
                        hist = Counter({2*d: num for d, num in old_faces.items()})
                        hist[4] += 3*m
                        hist[6] += 3*(length-1)*m
                        assert Counter(map(len, kernel.plane.faces)) == +hist
                        if length == 1:
                            assert nx.node_connectivity(graph_of(received)) == 3
                        counts['polyhedral face histograms'] += 1
                for w, u in product(native_words, repeat=2):
                    coarse_d = sum(x != y for x, y in zip(w, u))
                    fine_d = sum(x != y for x, y in zip(model.extend(w), model.extend(u)))
                    if model is capped:
                        assert fine_d == (3*length+1)*coarse_d
                    else:
                        changes = sum(w[v-1] != u[v-1] for _, _, v, _ in model.copies)
                        assert fine_d == coarse_d+(2*length+4)*changes
                    counts['exact encoded pair distances'] += 1
                for it in range(3):
                    p = (5, 7, 11)[it]
                    weights = [(rng.randrange(p), rng.randrange(p)) for _ in received]
                    if it:
                        weights = [(rng.randrange(1,p), rng.randrange(1,p)) for _ in received]
                    expected = sum(prod(pair[b] for pair,b in zip(weights,word)) for word in encoded) % p
                    if model is capped:
                        pulled = capped.pull_weights(weights, p)
                        assert expected == sum(prod(pair[b] for pair,b in zip(pulled,w))
                                               for w in native_words) % p
                    mapped = [None]*len(labels)
                    for j, (v, flip) in enumerate(zip(labels, flips)):
                        mapped[v-1] = weights[j][::-1] if flip else weights[j]
                    assert kernel.solve(mapped, p)[0] == expected
                    counts['scrambled weighted sites'] += len(received)
                for _ in range(12):
                    coarse = tuple(rng.randrange(2) for _ in old)
                    optimal = model.extend(coarse)
                    assert loss(model.rows, optimal) == loss(old, coarse)
                    arbitrary = tuple(x ^ (rng.randrange(12) == 0) for x in optimal)
                    assert loss(model.rows, arbitrary) >= loss(old, arbitrary[:m])
                    counts['pinned and perturbed numbered rows'] += 2*len(received)
                counts['opposite-source contractions'] += 1
    return counts


def native_controls():
    counts = Counter()
    for old in sources()[:2]:
        goal, coarse = min((loss(old, w), w) for w in product(range(2), repeat=len(old)))
        for model in (ClauseTubes(old, 3), PaddedSource(old, TwoPhaseWire(2), [(0, 0)])):
            logical = [tuple(v-1 for v in row) for row in model.rows]
            plane = PlanePhase(logical, simple_dual=False)
            bit_word = model.extend(coarse)
            assert plane.loss(bit_word) == goal
            counts['numbered native clauses'] += numbered_loss(plane, bit_word)
            counts['complete native words'] += 4
            xs = [z3.Bool(f'p{i}') for i in range(plane.m)]
            constraints = assertions(model.rows, xs)
            solver = z3.Solver()
            solver.add(*(x == bool(b) for x, b in zip(xs, coarse)))
            if goal:
                solver.add(z3.PbLe([(z3.Not(c), 1) for c in constraints], goal-1))
                assert solver.check() == z3.unsat
            else:
                solver.add(*constraints)
                assert solver.check() == z3.sat
            counts['global pinned SMT checks'] += 1
    return counts


if __name__ == '__main__':
    for check in (clause_controls, wire_controls, complete_sources, native_controls):
        print(check.__name__, dict(check()), flush=True)
