"""An unbounded family of unresolved files with two public possible continuations."""

from collections import Counter
from fractions import Fraction as F
from itertools import product

from rewinding_a_known_caller_with_live_affine_prism_slots import (
    H, I, LEFT, RIGHT, Z, effect, files, mul,
)


def local_bit(w):
    """One phase query. Start in |0>, apply H, the phase on lanes 0, 1, then H."""
    a, b = 1 - 2*(w & 1), 1 - 2*((w >> 1) & 1)
    lanes = (a+b, a-b)
    assert sorted(map(abs, lanes)) == [0, 2]
    return int(lanes[1] != 0)


def local_attempt(guess, indicator):
    # Both labels are prepared with probability half. Keep only the matching one.
    for h, bank in enumerate(files("parity")):
        for w in bank:
            p = local_bit(w)
            if h == p ^ guess ^ indicator:
                # The hidden class controls no operation on the caller's qubit.
                yield (w, p), mul(Z, H) if p else H, F(1, 16)


def release(labels, words, op, cost, supplied=None):
    # Either measure the last rotated qubit or select a fresh fair bit.
    for flag, r, final in ((0, 0, I), (0, 1, I), (1, 0, LEFT), (1, 1, RIGHT)):
        if supplied is not None and supplied != r:
            continue
        if any(h != (local_bit(w) ^ r) for h, w in zip(labels, words)):
            continue
        final_op = mul(final, op)
        for w in reversed(words):
            final_op = mul(Z if w >> 2 else I, final_op)
        yield (labels, words, flag, r), final_op, cost/(2 if flag else 4)


def direct(n):
    # One term for every complete history of actual files with its exact instrument.
    for words in product(range(8), repeat=n):
        labels = tuple(w.bit_count() % 2 for w in words)
        op = I
        for w in words:
            op = mul(mul(Z, H) if ((w ^ (w >> 1)) & 1) else H, op)
        yield from release(labels, words, op, F(1, 8**n))


def twice_normalized(n):
    for r in range(2):
        for indicator in range(2):
            assert effect(local_attempt(r, indicator)) == (F(1,2), 0, 0, F(1,2))
        for history in product(tuple(local_attempt(r, 0)), repeat=n):
            labels = tuple(row[0][1] ^ r for row in history)
            words = tuple(row[0][0] for row in history)
            op = I
            # The global guess costs 1/2. Each local normalization doubles weights.
            cost = F(1, 2)
            for _, k, weight in history:
                op, cost = mul(k, op), 2*weight*cost
            yield from release(labels, words, op, cost, r)


if __name__ == "__main__":
    for n in (1, 2, 3, 4, 5):
        ref = Counter(direct(n))
        got = list(twice_normalized(n))
        assert effect(got) == (F(1,2), 0, 0, F(1,2))
        # For fixed r each w has four possibilities, then two flag values.
        assert len(ref) == 4 * 4**n
        assert Counter((obs, k, 2*p) for obs,k,p in got) == ref
        assert effect(ref) == I
        choices = {x[0][0] for x in ref}
        assert len(choices) == 1 << n
        siblings = {}
        for (h, words, _, _), _, _ in ref:
            prefix = tuple(local_bit(w) for w in words)
            siblings.setdefault(prefix,set()).add(h)
        assert len(siblings) == 1 << n
        assert all(len(s) == 2 for s in siblings.values())
        print("Live files, global choices, future list, paths, local attempts in compiled word",
              n, len(choices), 2, len(ref), 9*n)
