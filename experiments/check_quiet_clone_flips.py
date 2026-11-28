"""Check native quiet-opportunity identities and the exact Gibbs repair-rate completion."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from active_core_sets_on_the_split_expander import EXPECTED
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from quiet_clone_flips_on_split_cycles import CloneState, observe
from walking_after_mandatory_occurrence_splitting import SplitRows


def canonical(model, k):
    bits = [0]*model.clones
    for name, fiber in model.fibers.items():
        role = 0 if name <= 2*k else 1 if name <= 4*k else 2+(name-4*k-1)%3
        for v, value in zip(fiber, EXPECTED[role], strict=True):
            bits[v-1] = int(value)
    return bits


def literal_edge_sum(state, model, rng):
    bits = state.bits + [rng.randrange(2) for _ in range(model.sites-model.clones)]
    loss, choices = model.physical_choices(bits)
    assert loss == state.loss
    assert all(state.a[i] == choices[i+1] for i in range(model.clones))
    c = sum(bits[v-1] > bits[w-1] for fiber in model.fibers.values()
            for v, w in zip(fiber, fiber[1:]+fiber[:1]))
    drift = completed_drift = opposites = isolated = quiet_flat = 0
    for i, bit in enumerate(bits[:model.clones]):
        opposite = (bits[state.prev[i]] != bit)+(bits[state.next[i]] != bit)
        drift += choices[i+1]*(1-opposite)
        completed_drift += state.flip_threshold(i, True)*(1-opposite)
        assert state.reverse_only_threshold(i)*(1-opposite) == state.flip_threshold(i, True)*(1-opposite)
        quiet_flat += opposite == 0 and not choices[i+1]
        opposites += opposite*int(any(j < model.work_count and state.true[j] == 0
                                      for j, _ in state.rows_at[i]))
        isolated += opposite == 2
    w = sum(j == 0 for j in state.true[:model.work_count])
    assert c == state.descents and loss == w+c
    assert state.quiet == quiet_flat
    assert drift == state.descent_drift3() == 3*w-opposites-isolated
    assert drift >= max(3*w-6*c, state.n-6*c-state.quiet)
    # Multiply L C >= n/6-(5/3)C by six for this completed generator.
    assert completed_drift >= state.n-10*c
    return 3*loss


def exhaustive(rng):
    rows = ((1, 2, 3), (-1, -2, 3), (1, -2, -3))
    model = SplitRows(rows)
    multiplicities = Counter()
    directed = native_choices = 0
    for word in product(range(2), repeat=model.clones):
        state = CloneState(model, word)
        native_choices += literal_edge_sum(state, model, rng)
        for i in range(model.clones):
            f, a = state.loss, state.a[i]
            rate = state.flip_threshold(i, True)
            minimal = state.reverse_only_threshold(i)
            state.flip(i)
            b = state.a[i]
            assert 0 <= min(a, b) <= max(a, b) <= 2 and a+b <= 3
            assert state.loss == f+b-a
            assert F(rate, 2**f) == F(state.flip_threshold(i, True), 2**state.loss)
            assert F(minimal, 2**f) == F(state.reverse_only_threshold(i), 2**state.loss)
            assert minimal == (2*a if a else int(b != 0))
            multiplicities[a, b] += 1
            state.flip(i)
            assert state.loss == f and state.bits == list(word)
            directed += 1
    assert len(multiplicities) == 8
    return directed, native_choices, sorted(multiplicities.items())


def printed(rng):
    words = exits = 0
    for k in (4, 9, 16):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        for j in range(20):
            bits = (canonical(model, k) if j == 0 else [0]*model.clones if j == 1
                    else [rng.randrange(2) for _ in range(model.clones)])
            state = CloneState(model, bits)
            if j == 0:
                assert state.loss == 27*k and state.descents == 17*k
            for _ in range(3):
                exits += literal_edge_sum(state, model, rng)
                i = rng.randrange(model.clones)
                state.flip(i)
                fresh = CloneState(model, state.bits)
                assert (state.descents, state.quiet) == (fresh.descents, fresh.quiet)
                words += 1
    return words, exits


def lower_barrier():
    # Check exact native clock drift on every cyclic word and all permitted
    # sitewise rate extremes, minimizing separately at each signed change.
    checked = 0
    for length in (6, 7, 8):
        for bits in product(range(2), repeat=length):
            c = sum(a > b for a, b in zip(bits, bits[1:]+bits[:1]))
            for alpha in (F(1, 60), F(2, 15), F(1, 6), F(1, 3)):
                drift = F(0)
                for i, bit in enumerate(bits):
                    step = 1-(bits[i-1] != bit)-(bits[(i+1)%length] != bit)
                    drift += step*(alpha if step >= 0 else F(2, 3))
                assert drift >= alpha*length-(2*alpha+F(4, 3))*c
                checked += 1
    assert F(48, 6)/(F(2, 6)+F(4, 3)) == F(24, 5)
    assert F(6, 6)/(F(2, 6)+F(4, 3)) == F(3, 5)
    return checked


def trajectories():
    outputs = []
    for k, seed in ((8, 1298), (16, 9517), (24, 18101)):
        rng = Random(seed)
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        for completed in (False, True):
            state = CloneState(model, canonical(model, k))
            samples = observe(state, rng, (8, 32, 64, 128, 256), 3, completed)
            outputs.append((k, completed, [(s.end, s.loss, s.descents,
                                            round(s.average_quiet/k, 3)) for s in samples]))
    return outputs


if __name__ == "__main__":
    rng = Random(205291)
    print("Complete directed balance checks and native choices", exhaustive(rng), flush=True)
    print("Actual printed words and all their failed choices", printed(rng), flush=True)
    print("Extremal rate checks on whole cycles", lower_barrier(), flush=True)
    for probe in trajectories():
        print("Canonical probe (clock, loss, descents, weighted quiet per k)", probe)
