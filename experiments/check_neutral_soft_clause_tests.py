"""Check finite clause penalties on the neutral opposed-pair SAT readout."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_affine_xor_path_evidence import direct_loss
from neutral_pair_entropy_sat import compile_neutral_sat, signed_clause_bank
from residual_loss_after_xor_extraction import PacketSystem
from sampling_zero_valid_physical_parity_tables import table_index
from trellis_for_residual_native_loss import NativeLossTrellis


def neutral_sector_odds(instance, eta, *, order=None, width_limit=None):
    """Return certified width, exact reference odds and enclosing physical odds."""
    eta = Fraction(eta)
    if not 0 <= eta <= 1:
        raise ValueError("the final-clause penalty must lie between zero and one")
    rows = tuple(row for row, enabled in zip(instance.clauses, instance.enabled) if enabled)
    # All old assignments count, even ones that violate a visible four-clause XOR packet.
    model = NativeLossTrellis(PacketSystem(instance.variables, (), frozenset(), rows),
                              order=order, width_limit=width_limit)
    weighted_count = sum(n * eta**loss for loss, n in model.by_loss.items())
    odds = (1 + (1 << len(instance.reward_bits)) * weighted_count) / (1 << len(instance.baseline_bits))
    envelope = 1 << ((instance.rounds.width + 199) // 200)
    return max(model.widths), odds, odds / envelope, odds * envelope


def printed_loss_counts(instance):
    """Hard copy trees identify all occurrences. Test the remaining printed masks."""
    rounds = instance.rounds
    final_indices = {5 * (slot + 1): slot for slot, enabled in enumerate(instance.enabled) if enabled}
    counts = Counter()
    word_count = 1 << (max(rounds.wire_signals) + 1)
    for logical in range(word_count):
        raw = rounds.expand(logical)
        failures = 0
        for index, (scope, mask) in enumerate(rounds.gate_tables):
            if (mask >> table_index(scope, raw)) & 1:
                continue
            if index not in final_indices:
                break
            failures |= 1 << final_indices[index]
        else:
            assert 2 * raw.bit_count() == rounds.width and (raw & 1) == (logical & 1)
            counts[raw & 1, failures] += 1
    return counts, word_count


def source_loss_counts(instance):
    counts = Counter({(0, 0): 1 << len(instance.baseline_bits), (1, 0): 1})
    for values in product((0, 1), repeat=len(instance.variables)):
        word = dict(zip(instance.variables, values))
        failures = 0
        for slot, (row, enabled) in enumerate(zip(instance.clauses, instance.enabled)):
            if enabled and direct_loss([row], word):
                failures |= 1 << slot
        counts[1, failures] += 1 << len(instance.reward_bits)
    return counts


def small_controls():
    words = comparisons = 0
    for clauses, flags in [
        ([(1, 2, 3)], [True]),
        ([(1, 1, 1), (-1, -1, -1)], [True, True]),
        ([(1, -2, 1), (-2, 1, 2)], [True, False]),
    ]:
        instance = compile_neutral_sat(clauses, enabled=flags, pools=(1, 2))
        actual, count = printed_loss_counts(instance)
        expected = source_loss_counts(instance)
        assert actual == expected
        words += count
        for soft in range(1 << len(clauses)):
            for eta in (Fraction(0), Fraction(1, 17), Fraction(1, 2), Fraction(1)):
                z = [
                    sum(n * eta**f.bit_count() for (s, f), n in actual.items()
                        if s == bit and (f & ~soft) == 0)
                    for bit in (0, 1)
                ]
                source_weight = 0
                for values in product((0, 1), repeat=len(instance.variables)):
                    word = dict(zip(instance.variables, values))
                    failed = [j for j, row in enumerate(clauses) if flags[j] and direct_loss([row], word)]
                    if all(soft >> j & 1 for j in failed):
                        source_weight += eta**len(failed)
                assert z == [2, 1 + 4 * source_weight]
                if soft == (1 << len(clauses)) - 1:
                    assert neutral_sector_odds(instance, eta)[1] == z[1] / z[0]
                comparisons += 1
    return words, comparisons


def bank_controls():
    """Compare the physical odds bounds using exact integer powers."""
    corners = [tuple(v * s for v, s in zip((1, 2, 3), signs)) for signs in product((-1, 1), repeat=3)]
    for n in (4, 5, 6):
        obj = signed_clause_bank(n, corners)
        enabled = [row for row, include in zip(obj.clauses, obj.enabled) if include]
        allowed = []
        for bits in product((0, 1), repeat=n):
            word = dict(enumerate(bits, 1))
            assert direct_loss(enabled, word) == 1
            if direct_loss(enabled[1:], word) == 0:
                allowed.append(word)
                assert direct_loss(enabled[:1], word) == 1
        assert len(allowed) == 1 << (n - 3)
        p, width = len(obj.baseline_bits), obj.rounds.width
        # Unnormalized homogeneous on/off odds with a single penalty eta=2^-256.
        odds = Fraction(1, 2**p) + Fraction(2**(p+n-3), 2**256)
        if n == 4:
            assert odds**200 * 2**width < Fraction(1, 2**(200*69))
        else:
            assert odds**200 > 2**(width + 200*96)
        print(f"{n} variables, {len(obj.clauses)} slots, p={p}, K={width}, near-witnesses={len(allowed)}")


def cycle_controls():
    for n in (12, 32):
        scopes = [tuple(1 + (i+j) % n for j in range(3)) for i in range(n)]
        yes = [row for row in scopes for _ in range(9)]
        no = [tuple(v*s for v, s in zip(row, signs))
              for row in scopes for signs in product((-1, 1), repeat=3)] + scopes
        for rows, is_yes in ((yes, True), (no, False)):
            instance = compile_neutral_sat(rows)
            width, _, lower, upper = neutral_sector_odds(instance, Fraction(1, 2**256), width_limit=8)
            if is_yes:
                assert lower > 3
            else:
                assert upper < Fraction(1, 3)
            print(f"Connected {n}-site cycle, {len(rows)} slots, YES={is_yes}, certified width {width}")


if __name__ == "__main__":
    words, comparisons = small_controls()
    print(f"{words} logical words tested against physical port masks, {comparisons} two-sector comparisons")
    bank_controls()
    cycle_controls()
