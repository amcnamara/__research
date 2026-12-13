"""Tests invariant success on arbitrary incoming caller states, including a reference."""

from collections import Counter
from fractions import Fraction as F

from rewinding_a_known_caller_with_live_affine_prism_slots import (
    Active, Caller, H, I, LEFT, RIGHT, Released, Transcript, chain, effect, mul,
)


def compare(caller, st, default=0, lo=0):
    true = caller.direct(lo, len(caller.script), st, default)
    built = caller.recursive(lo, len(caller.script), st, default)
    assert effect(true) == effect(built) == I
    # Match the full branch Kraus operators, including amplitudes and each disclosed sign.
    assert Counter(true) == Counter(built)
    # An entangled input retains nonzero Schmidt rank two exactly for invertible operators.
    entangled = sum(a*d != b*c for _, (a,b,c,d), _ in true)
    return len(true), entangled


def fixed_and_dynamic():
    for dynamic, first in ((False, "parity"), (True, "parity"), (True, "ring")):
        caller = Caller(chain(3)+"RR", dynamic, first)
        size, entangled = compare(caller, Transcript())
        assert entangled
        result = caller.recursive(0, len(caller.script), Transcript(), 0)
        histories = {tuple(r.opened for r in out.replies) for out, _, _ in result}
        used = [caller.counts["used"+str(i)] for i in range(3)]
        assert all(used)
        if dynamic:
            assert len(histories) > 1 and len({len(h) for h in histories}) > 1
        else:
            assert histories == {(0, 1, 3)}
        print("Input, adaptive, paths, entangled paths, observed orders, interval effects,"
              " attempt counts at 0/1/2 live",
              first, dynamic, size, entangled, sorted(histories), caller.counts["nodes"], used,
              flush=True)
    # The target can stop before the last choice and still retain the earlier releases.
    stop = Caller("OOCO", True)
    for default in range(4):
        compare(stop, Transcript(), default)
    print("Unchosen final slots, defaults, scalar effects", 4, stop.counts["nodes"])


def arbitrary_inputs():
    # Already-live registers are fixed files, possibly inconsistent with previous choices.
    n = 0
    caller = Caller("RRCOCR", True)
    for received in range(8):
        for slot in range(2):
            for bit in (0, 1):
                active = [None, None]
                active[slot] = Active(-2, received, bit)
                history = (Released(-3, 1-slot, received^6, bit, 1),)
                incoming = Transcript(tuple(active), history)
                for default in range(4):
                    compare(caller, incoming, default, 2)
                    n += 1
    print("Incoming registers, all passed", n, "interval effects", caller.counts["nodes"])


def negative_controls():
    # A measured flag opens slot zero only when its result is one.
    # Requiring guesses only for the live slot implements an unintended filter.
    p0 = F(1, 1)
    p1 = F(1, 2)
    bad = effect([(None, mul(LEFT,H), p0/2), (None, mul(RIGHT,H), p1/2)])
    assert bad == (F(3,4), F(1,4), F(1,4), F(3,4))
    good = effect([(None, mul(LEFT,H), F(1,8)), (None, mul(RIGHT,H), F(1,8))])
    assert good == (F(1,4), 0, 0, F(1,4))
    # Three-sign parity is hidden for one query. Two coherent probes recover all three.
    # The first learns xor of positions 0,1. The second reads position 2 directly.
    matches = [0, 0]
    for word in range(8):
        a = (1-2*(word&1), 1-2*((word >> 1)&1))
        b = (a[0]+a[1], a[0]-a[1])
        distinguished = int(b[1] != 0) ^ (word >> 2)
        for flip in range(2):
            matches[flip] += (distinguished^flip) == word.bit_count()%2
    assert matches == [8, 0]
    print("Unpadded and padded effects, over-budget matching guesses", bad, good, matches)


if __name__ == "__main__":
    fixed_and_dynamic()
    arbitrary_inputs()
    negative_controls()
