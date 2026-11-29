"""Literal closing stars, rational phase cancellation and exact coherent count circuits."""

from collections import defaultdict
from itertools import product
from math import lcm
from random import Random

from alternating_heads_in_native_phases import cycle_clauses
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from counting_marked_sites_with_the_native_anchor import NativeAnchorCount


def printed_stars():
    controls = 0
    for decorated, k in product((False, True), (4, 6, 10, 16)):
        model = NativeAnchorCount(k, decorated)
        anchor, _, blocks = print_native(cycle_clauses(k), decorated)
        stride = len(blocks)//k
        for slot, bank in model.banks.items():
            pairs = model.closing_rows[slot]
            for i, wire in enumerate(bank):
                block = blocks[i*stride+slot]
                assert wire == -block[2*(5+2*decorated)][1]
                pad = block[-1][-1]
                masks = literal_masks(pairs[2*i:2*i+2])
                for a, d, z in product(range(2), repeat=3):
                    word = (a << (anchor-1)) | (d << (wire-1)) | (z << (abs(pad)-1))
                    assert loss(masks, word) == a*d
                    controls += 1
    return controls


def phase_controls():
    phases = 0
    for k in (4, 6, 8, 12, 18, 32, 64, 100):
        model = NativeAnchorCount(k)
        gates = list(model.gates())
        layers = [terms for op, terms in gates if op == "cost"]
        assert len(layers) == 3*len(model.digit_slots)
        assert sum(op == "h" and wires == (model.anchor,) for op, wires in gates) == 4*len(model.digit_slots)
        for count in range(k+1):
            occupancies = {model.flag_slot: count}
            for j, slot in enumerate(model.digit_slots):
                first, broadcast, inverse = layers[3*j:3*j+3]
                angle = sum(a*occupancies[s] for s, a in first)
                assert angle == count >> j
                assert sum(a*occupancies[s] for s, a in inverse) == -angle
                assert broadcast == ((slot, 1),)
                occupancies[slot] = k*((count >> j) & 1)
                phases += 1
    return phases


def evolve(model, gates, amplitudes):
    """Propagate integer amplitudes, omitting the common 1/sqrt(2) per Hadamard."""
    hadamards = charges = 0
    for op, data in gates:
        if op == "h":
            for wire in data:
                bit = 1 << (wire-1)
                new = defaultdict(int)
                for word, amp in amplitudes.items():
                    new[word & ~bit] += amp
                    new[word | bit] += -amp if word & bit else amp
                amplitudes = {word: amp for word, amp in new.items() if amp}
                hadamards += 1
        else:
            assert op == "cost"
            rows = tuple(model.addressed_rows(data))
            scale = lcm(*(angle.denominator for _, angle in rows))
            terms = [(literal_masks([row])[0], int(angle*scale)) for row, angle in rows]
            updated = {}
            for word, amp in amplitudes.items():
                exponent = sum(value for (pos, neg), value in terms
                               if not word & pos and (word & neg) == neg)
                # Individual rows can carry fractional pi. On each reachable basis
                # word the whole commuting layer has a real integer-pi exponent.
                multiple, remainder = divmod(exponent, scale)
                assert not remainder
                updated[word] = -amp if multiple % 2 else amp
                charges += 1
            amplitudes = updated
    assert hadamards % 2 == 0
    return amplitudes, 1 << (hadamards//2), charges


def coherent_controls():
    rng = Random(905172)
    inputs = phases = 0
    for decorated, k in product((False, True), (4, 6)):
        ell = (k-1).bit_length()
        # Exercise a non-default bank assignment on the decorated print.
        slots = dict(flag_slot=4*ell-1, digit_slots=tuple(range(ell, -1, -1))) if decorated else {}
        model = NativeAnchorCount(k, decorated, **slots)
        reserved = (1 << (model.anchor-1)) | sum(1 << (v-1) for row in model.banks.values() for v in row)
        start, expected = {}, {}
        for mask in range(1 << k):
            flags = sum(((mask >> i) & 1) << (v-1) for i, v in enumerate(model.banks[model.flag_slot]))
            # Spectators include arbitrary closing pads and may be entangled with flags.
            word = (rng.getrandbits(model.size) & ~reserved) | flags
            counted = word
            for j, slot in enumerate(model.digit_slots):
                if (mask.bit_count() >> j) & 1:
                    counted |= sum(1 << (v-1) for v in model.banks[slot])
            weight = (-1 if mask % 3 == 1 else 1)*(mask+1)
            start[word] = expected[counted] = weight
        gates = list(model.gates())
        inverse = [(op, tuple((s, -a) for s, a in data) if op == "cost" else data)
                   for op, data in reversed(gates)]
        for program, source, target in ((gates, start, expected), (inverse, expected, start)):
            final, scale, count = evolve(model, program, source)
            assert final == {word: scale*amp for word, amp in target.items()}
            phases += count
            inputs += len(source)
    return inputs, phases


if __name__ == "__main__":
    print("Literal closing-star assignments", printed_stars())
    print("Exact reachable extract and inverse phases", phase_controls())
    print("Coherent basis branches forward and inverse, literal layer charges", coherent_controls())
