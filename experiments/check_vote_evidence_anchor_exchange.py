"""Check the exact two-anchor exchange on rational factors and named cold path evidence."""

from fractions import Fraction as F
from math import prod
from random import Random

from check_conditioning_decoded_vote_layers import absolute_mass, raw_bit
from check_sampling_decoded_balanced_vote_layers import signed_fixture
from conditional_vote_chart_counts import covered_baseline
from conditioning_decoded_vote_layers import ConditionalVoteLaw, NativeEvidence, free_components
from vote_evidence_anchor_exchange import CoveredEvidence, anchor_ratio, choose_anchor


def unary(a, b):
    return {(0,): F(a), (1,): F(b)}


def total(base, table):
    return sum(base[x] * value for x, value in table.items())


def bridge_trace(tables, direction):
    """Record the actual forward/reverse schedule with a fixed auxiliary assignment."""
    records = []

    def zero(i, old, rng):
        records.append((i, dict(old)))
        return (0,)

    estimate = anchor_ratio(tables, (F(1), F(1)), zero, direction, Random(1))
    following = list(tables[1-direction])
    reversed_steps = []
    for i, old in reversed(records):
        reversed_steps.append((i, old, following[i]))
        following[i] = old
    assert tuple(following) == tables[direction]
    steps = list(reversed(reversed_steps))
    assert estimate == prod(new[(0,)] / old[(0,)] for i, old, new in steps)
    return steps


def one_tape(tables, scales, direction, steps, tape):
    count = 0
    expected = scales[1-direction] / scales[direction]

    def recorded(index, table, rng):
        nonlocal count, expected
        i, old, new = steps[count]
        assert index == i and table == old
        x = tape[count]
        expected *= new[x] / old[x]
        count += 1
        return x

    actual = anchor_ratio(tables, scales, recorded, direction, Random(2))
    assert count == len(tape) and actual == expected
    return actual


def scripted_race(tables, scales, moves, random_choices, selected):
    # Supply every conditional auxiliary key and check every integer coin denominator.
    auxiliary = iter((i, old, x) for steps, tape in moves for (i, old, _), x in zip(steps, tape))
    choices = iter(random_choices)

    def draw(index, table, rng):
        i, old, x = next(auxiliary)
        assert index == i and table == old
        return x

    class Script:
        def randrange(self, stop):
            denominator, value = next(choices)
            assert stop == denominator and 0 <= value < stop
            return value

    assert choose_anchor(tables, scales, draw, Script()) == selected
    assert next(auxiliary, None) is None and next(choices, None) is None


def rational_exchange():
    base = (unary(2, 7), unary(5, 3))
    tables = ((unary(1, F(3, 4)), unary(F(2, 3), 1)),
              (unary(F(3, 4), 1), unary(1, F(4, 5))))
    steps = bridge_trace(tables, 0)
    reverse = bridge_trace(tables, 1)
    assert steps == [(i, new, old) for i, old, new in reversed(reverse)]
    assert {i for i, old, new in steps} == {0, 1}

    # Price the entire auxiliary path distribution without enumerating its 2^D atoms.
    best = []
    best_ratio = p_best = q_best = mean = F(1)
    runner_up_multiplier = F(0)
    for i, old, new in steps:
        low, high = sorted(old, key=lambda x: new[x] / old[x])
        lower, upper = new[low]/old[low], new[high]/old[high]
        assert 0 < lower < upper
        best.append(high)
        best_ratio *= upper
        runner_up_multiplier = max(runner_up_multiplier, lower/upper)
        before, after = total(base[i], old), total(base[i], new)
        p_best *= base[i][high]*old[high] / before
        q_best *= base[i][high]*new[high] / after
        mean *= after/before
    runner_up = best_ratio * runner_up_multiplier
    scale = (1/best_ratio + 1/runner_up)/2
    scales = (F(1), scale)
    assert scale*runner_up < 1 < scale*best_ratio and 0 < p_best < 1
    assert q_best / p_best == best_ratio / mean
    masses = tuple(scales[a] * prod(total(b, table) for b, table in zip(base, tables[a]))
                   for a in (0, 1))
    assert scale * mean == masses[1] / masses[0]

    # Only the maximizing tape is clipped forward; all the other tapes clip in reverse.
    forward_accept = scale*mean - p_best*(scale*best_ratio-1)
    reverse_accept = 1 - q_best*(1 - 1/(scale*best_ratio))
    assert 0 < min(forward_accept, reverse_accept) <= max(forward_accept, reverse_accept) < 1
    assert max(forward_accept, reverse_accept) >= F(7, 8)
    assert masses[0] * forward_accept == masses[1] * reverse_accept
    assert forward_accept/(forward_accept+reverse_accept) == masses[1]/sum(masses)

    rng = Random(628)
    tapes = [best, [(1-x[0],) for x in best]]
    tapes += [[(rng.randrange(2),) for _ in steps] for _ in range(8)]
    for tape in tapes:
        forward = one_tape(tables, scales, 0, steps, tape)
        backward = one_tape(tables, scales, 1, reverse, list(reversed(tape)))
        assert forward * backward == 1
    worst = tapes[1]
    low_ratio = scale * prod(new[x]/old[x] for (_, old, new), x in zip(steps, worst))
    assert low_ratio < 1
    scripted_race(tables, scales, [(steps, best)], [(2, 1), (1, 0)], 1)
    scripted_race(tables, scales, [(steps, worst), (reverse, list(reversed(worst)))],
                  [(2, 1), (low_ratio.denominator, low_ratio.denominator-1), (2, 0), (1, 0)], 0)
    return len(steps), 2*len(tapes), 2


def constant_controls():
    start = (unary(1, 5), unary(4, 3))
    finish = tuple({x: c*v for x, v in table.items()} for c, table in zip((2, 3), start))
    tables, scales = (start, finish), (F(7), F(2))

    def unused(*args):
        raise AssertionError("a scalar anchor change requested an auxiliary component draw")

    for direction, expected in ((0, F(12, 7)), (1, F(7, 12))):
        assert anchor_ratio(tables, scales, unused, direction, Random(3)) == expected
    rng = Random(398)
    selected = [choose_anchor(tables, scales, unused, rng) for _ in range(24)]
    assert set(selected) == {0, 1}
    return len(selected)


def native_exchange():
    law = ConditionalVoteLaw(signed_fixture(3), verify_gap=True)
    g = law.centers[0]
    shores = {v: raw_bit(g, v) for v in (1, 2, 3, 4)}
    anchor = max(law.names) + 1
    # Each of these rows has two true fixed literals, so both anchor values are affordable.
    rows = (3, 9)
    assert {abs(law.clauses[i][-1]) for i in rows} == {5, 6}
    for i in rows:
        assert all(shores[abs(v)] ^ (v < 0) for v in law.clauses[i][:2])
    private = {anchor+1+10*i: 0 for i in rows}
    pins = shores | private
    evidence = NativeEvidence(law, pins)
    baseline = covered_baseline(law, shores)
    assert baseline is not None and baseline[2] == shores
    assert set(free_components(law, shores)) == {(5,), (6,)}
    expected = [absolute_mass(law, pins | {anchor: a}) for a in (0, 1)]
    assert expected[0] != expected[1]
    normalizer = sum(expected)
    left, right = ({v: b} for v, b in private.items())
    assert normalizer * absolute_mass(law, shores) != (
        absolute_mass(law, shores | left) * absolute_mass(law, shores | right))

    draws = 0
    for a in (None, 0, 1):
        held = pins if a is None else pins | {anchor: a}
        exact = normalizer if a is None else expected[a]
        model = CoveredEvidence(NativeEvidence(law, held), baseline)
        low, high = model.partition_interval(F(1, 10))
        assert 0 < low == high == exact
        for j in range(2):
            if a is None and j == 1:
                # Exercise the live gas bridge on this small exactly priced fixture
                # by disabling only its precomputed conditional enumeration tables.
                assert len(model.components) == 2 and all(c.states is not None for c in model.components)
                for c in model.components:
                    c.states = None
            word = model.sample(Random(173 + 29*j + (0 if a is None else a+1)))
            assert set(word) == set(range(1, anchor+10*len(law.clauses)+1))
            assert all(word[v] == bit for v, bit in held.items())
            draws += 1
    return len(rows), len(expected)+1, draws


if __name__ == "__main__":
    print("two-component bridge steps, exact oriented tape weights, scripted anchor races",
          *rational_exchange(), flush=True)
    print("constant-shape selector draws without an auxiliary", constant_controls(), flush=True)
    print("signed native components, certified count intervals, full draws", *native_exchange(), flush=True)
