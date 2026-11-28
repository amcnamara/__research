"""Check the four uniform pulses, local refunds and full witness on renamed covers."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import islice
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_ordinary_clause_covers_at_five_row_junctions import scramble
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from check_uniform_cost_witness_on_ordinary_covers import (
    character, check_link_unitary, compiled, mask, root_energy,
)
from four_pulse_cover_witness import FourPulseCircuit
from local_seeds_on_ordinary_source_covers import signed_double_covers, sparse_scopes
from ordinary_clause_covers_at_five_row_junctions import ordinary_cover
from uniform_cost_witness_on_ordinary_covers import pinned_polynomial


def check_window(operations, turns, selected_masks, coefficients, literal, word, counts):
    """Compare every nonconstant coefficient, then evaluate original rows at two words."""
    flips = 0
    pulses = []
    fields = Counter()
    for op, args in operations:
        if op == 'X':
            flips ^= mask(args)
        elif op == 'all_phase':
            pulses.append((args, flips))
        else:
            assert op == 'exp_iZ'
            angle, sites = args
            for site in sites:
                bit = mask((site,))
                fields[bit] += angle * character(bit, flips)
    assert len(pulses) == 4 and flips == 0
    for support in coefficients.keys() | fields.keys() | selected_masks:
        if support:
            raw = sum(angle * character(support, shift) for angle, shift in pulses)
            actual = coefficients.get(support, 0) * raw / 4 + fields[support]
            assert actual == (turns if support in selected_masks else 0)
    literal_delta = sum(angle * (loss(literal, word ^ shift) - loss(literal, shift))
                        for angle, shift in pulses)
    refund_delta = sum(angle * (character(bit, word) - 1) for bit, angle in fields.items())
    ideal_delta = turns * sum(character(s, word) - 1 for s in selected_masks)
    assert literal_delta + refund_delta == ideal_delta
    counts['windows'] += 1
    counts['literal_row_evaluations'] += 8 * len(literal)
    counts['refunded_windows'] += bool(fields)


def compare_instruction(actual, expected, plan):
    assert actual == expected
    op, args = actual
    if op == 'all_phase':
        return
    sites = args[1] if op.startswith('exp_') or op == 'phase_on_one' else args
    fibers = Counter(plan.base_name(v) for v in sites if v != plan.anchor)
    assert all(count == 2 for count in fibers.values())


def check_circuit(plan, rng):
    counts = Counter()
    counts['root_rows'], _ = root_energy(plan)
    terms = pinned_polynomial(plan.rows, plan.decorated)
    coefficients = {mask(scope): weight for scope, weight in terms.items()}
    lifts = defaultdict(list)
    for scope in terms:
        if scope:
            lifts[tuple(sorted(plan.base_name(v) for v in scope))].append(scope)
    assert all(len(pair) == 2 for pair in lifts.values())
    active = mask({v for scope in terms for v in scope})
    literal = [row for block in plan.blocks for row in literal_masks(block)]
    bits = [dict.fromkeys(range(1, plan.last + 1), 0) for _ in plan.roots]
    for branch, root in zip(bits, sorted(plan.roots), strict=True):
        branch[root] = 1

    emitted = iter(plan.instructions())
    pins, mult, root_field, anchor_field = plan.initial_uniform_pins()
    root_pulse = [('all_phase', Fraction(1, mult)),
                  ('phase_on_one', (Fraction(-root_field, mult), plan.roots)),
                  ('phase_on_one', (Fraction(-anchor_field, mult), {plan.anchor}))]
    preparation = [('X', pins), ('H', plan.roots | {plan.anchor}), *root_pulse,
                   ('exp_iX', (Fraction(1, 4), {plan.anchor})), *root_pulse,
                   ('exp_iX', (Fraction(-1, 8), plan.roots)), ('H', {plan.anchor}), ('X', pins)]
    for expected in preparation:
        compare_instruction(next(emitted), expected, plan)

    logical = iter(plan.steps())
    for batch in plan.batches():
        multiplicities = Counter(v for link in batch for v in link.support())
        shared = {v for v, count in multiplicities.items() if count > 1}
        assert shared <= {link.control for link in batch} - {link.target for link in batch}
        assert all(v <= plan.n for v in shared)
        counts['fanout_batches'] += bool(shared)
        steps = list(islice(logical, 11 if batch[0].previous else 5))
        for op, args in steps:
            if op == 'window':
                turns, supports = args
                operations = list(plan.window_instructions(turns, supports))
                for expected in operations:
                    compare_instruction(next(emitted), expected, plan)
                selected = {mask(s) for base in supports for s in lifts[base]}
                word = rng.getrandbits(plan.last) & active
                check_window(operations, turns, selected, coefficients, literal, word, counts)
            elif op.startswith('exp_'):
                turns, sites = args
                repetitions = Counter(sites)
                expected_angles = {v: turns * count for u, count in repetitions.items()
                                   for v in plan.lift_sites((u,))}
                observed_angles = Counter()
                for _ in set(repetitions.values()):
                    actual = next(emitted)
                    assert actual[0] == op
                    angle, names = actual[1]
                    for v in names:
                        observed_angles[v] += angle
                assert observed_angles == expected_angles
            else:
                compare_instruction(next(emitted), (op, plan.lift_sites(args)), plan)

        for link in batch:
            counts['unitary_columns'] += check_link_unitary(link, steps)
            for sites in lifts[link.support()]:
                actual = {plan.base_name(v): v for v in sites}
                for branch in bits:
                    branch[actual[link.target]] ^= branch[actual[link.control]] ^ link.offset

    assert next(logical, None) is None
    compare_instruction(next(emitted), ('X', plan.final_pins()), plan)
    assert next(emitted, None) is None
    for branch in bits:
        for v in plan.final_pins():
            branch[v] ^= 1
        assert sum(direct_loss(block, branch) for block in plan.blocks) == 0
        counts['completed_rows'] += len(literal)
    assert all(bits[0][i] != bits[1][i] for i in range(1, plan.anchor))
    counts['uniform_pulses'] = 2 + 4 * counts['windows']
    assert counts['uniform_pulses'] <= 72 * plan.height + 18
    return counts


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true', help='also emit the 8,192-clause base circuits')
    args = parser.parse_args()
    rng = Random(28277)
    fanout = [(-1, 2, 3), (1, 3, 4), (-1, 4, 5), (1, 2, 5)]
    sparse = [tuple(v if rng.randrange(2) else -v for v in row)
              for row in sparse_scopes(15, 3, 2)]
    counts = Counter()
    for source in (fanout, sparse):
        base, yes, _, walks = signed_double_covers(source)
        renamed = scramble(yes, 2, rng)
        assert renamed != yes
        for decorated in (False, True):
            counts.update(check_circuit(FourPulseCircuit(base, renamed, walks, decorated), rng))
    assert counts['fanout_batches'] and counts['refunded_windows']
    print('Renamed-cover four-pulse controls', dict(counts), flush=True)
    if args.large:
        base, yes, _, walks = signed_double_covers(ordinary_cover(32, 1, False))
        assert len(base) == 8192
        for decorated in (False, True):
            plan = FourPulseCircuit(base, scramble(yes, 2, rng), walks, decorated)
            pulses = sum(op == 'all_phase' for op, _ in plan.instructions())
            result = compiled(plan, True, False, rng)
            assert (plan.height, pulses) == (6, 162)
            print('Dense height, emitted phases and final rows across both branches',
                  plan.height, pulses, result['final_rows'], flush=True)


if __name__ == '__main__':
    main()
