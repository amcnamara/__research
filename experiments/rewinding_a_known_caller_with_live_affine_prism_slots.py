"""Exact branch instruments for a known qubit caller with two live affine slots.

A row (s, K, p) carries a classical register s and integer matrix K, with
channel weight p. Its action is p K rho K^T, tensored with identity on any
reference. No measuring or identifying the input state enters the simulator.
"""

from collections import Counter
from fractions import Fraction as F
from typing import NamedTuple

from tagged_rings_for_exact_affine_prism_switches import TaggedRing, parity


I = (1, 0, 0, 1)
H = (1, 1, 1, -1)
Z = (1, 0, 0, -1)
LEFT = (1, 0, 0, 0)
RIGHT = (0, 0, 0, 1)
ZERO = (0, 0, 0, 0)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def gram(k):
    a, b, c, d = k
    return mul((a, c, b, d), k)


def effect(paths):
    terms = Counter()
    for _, k, p in paths:
        terms[k] += p
    return tuple(sum((p*gram(k)[i] for k, p in terms.items()), F(0)) for i in range(4))


class Active(NamedTuple):
    opened: int
    word: int
    sign: int


class Released(NamedTuple):
    opened: int
    slot: int
    word: int
    choice: int
    outcome: int


class Transcript(NamedTuple):
    slots: tuple = (None, None)
    replies: tuple = ()


def demand(mid, out, lo, default):
    """At most one crossing file per slot. Ignore earlier and replacement files."""
    bits = used = 0
    for j, active in enumerate(mid.slots):
        if active is None or active.opened < lo:
            continue
        used |= 1 << j
        reply = next((r for r in out.replies if r.opened == active.opened), None)
        if reply is None:
            assert out.slots[j] == active
            choice = (default >> j) & 1
        else:
            choice = reply.choice
        bits |= choice << j
    return bits, used


def chain(m):
    return "O"+"OC"*(m-1)+"C"


def files(mode):
    if mode == "parity":
        return tuple(tuple(i for i in range(8) if parity(i) == h) for h in (0, 1))
    if mode == "ring":
        ring = TaggedRing(5, (0, 1))
        return tuple(tuple(ring.file(i, h) for i in range(32)) for h in (0, 1))
    raise ValueError("unknown file")


class Caller:
    def __init__(self, script, adaptive=False, first="parity"):
        self.script = script
        self.adaptive = adaptive
        self.first = first
        self.counts = Counter()
        self.memo = {}

    def step(self, i, st, default):
        """If default=None, expand both sides with unit weight for the reference sum."""
        active = list(st.slots)
        visits = [j for j in range(2) if active[j] is not None]
        releases = st.replies
        last = releases[-1].choice if releases else 0
        signal = sum(r.choice+2*parity(r.word & 3) for r in releases)
        command = self.script[i]
        if command == "O" and len(visits) < 2:
            if self.adaptive and i == 3 and last:
                # A previous choice decides whether the third file opens at all.
                yield st, H, F(1, 2)
                return
            slot = min(set(range(2))-set(visits))
            mode = self.first if i == 0 else "parity"
            classes = files(mode)
            for bit in range(2):
                if default is not None and bit != (default >> slot) & 1:
                    continue
                for word in classes[bit]:
                    active[slot] = Active(i, word, bit)
                    # Address is coherent between two lanes after a Hadamard.
                    a, b = signal%3, (signal+1)%3
                    plus = 1-2*((word >> a) & 1)
                    minus = 1-2*((word >> b) & 1)
                    k = (plus, plus, minus, -minus)
                    if mode == "ring":
                        # A second interleaved call at two other legal addresses.
                        plus = 1-2*((word >> 8) & 1)
                        minus = 1-2*((word >> 6) & 1)
                        k = mul((plus, plus, minus, -minus), k)
                        scale = 4
                    else:
                        scale = 2
                    yield Transcript(tuple(active), releases), k, F(1, scale*len(classes[bit]))
            return
        if command == "C" and visits:
            # Fair coin. Either keep the rotated state or measure in its two computational lanes.
            for outcome, op in enumerate((I, LEFT, RIGHT)):
                bit = int(outcome == 2) ^ last ^ parity(signal)
                order = sorted(visits, key=lambda j: active[j].opened)
                j = order[-1] if self.adaptive and bit else order[0]
                a = active[j]
                new = active[:]
                new[j] = None
                r = Released(a.opened, j, a.word, bit, outcome)
                k = mul(op, H)
                # A deterministic post-choice read of the complete revealed file.
                if (a.word >> ((i+1)%3)) & 1:
                    k = mul(Z, k)
                yield Transcript(tuple(new), releases+(r,)), k, F(1, 4)
            return
        # One later use of data disclosed by a previous choice.
        yield st, mul(Z, H) if signal & 1 else H, F(1, 2)

    def direct(self, lo, hi, st, default):
        """Offline reference. Fix all classes in advance and keep their matching paths."""
        paths = [(st, I, F(1))]
        for i in range(lo, hi):
            nxt = []
            for before, start, old in paths:
                for after, op, p in self.step(i, before, None):
                    if len(after.replies) > len(before.replies):
                        r = after.replies[-1]
                        if r.opened >= lo and r.choice != before.slots[r.slot].sign:
                            continue
                    k = mul(op, start)
                    if k != ZERO:
                        nxt.append((after, k, p*old))
            paths = nxt
        return [(out, k, p) for out, k, p in paths
                if all(a is None or a.opened < lo or a.sign == (default >> j) & 1
                       for j, a in enumerate(out.slots))]

    def recursive(self, lo, hi, st, default):
        key = (lo, hi, st, default)
        if key in self.memo:
            return self.memo[key]
        if hi == lo+1:
            result = list(self.step(lo, st, default))
        else:
            mid = (lo+hi)//2
            bins = [[] for _ in range(4)]
            for guess in range(4):
                for middle, a, p in self.recursive(lo, mid, st, guess):
                    for out, b, q in self.recursive(mid, hi, middle, default):
                        required, used = demand(middle, out, lo, default)
                        op = mul(b, a)
                        if op == ZERO:
                            continue
                        bins[required^guess].append((out, op, p*q/4))
                        self.counts["trials"] += 1
                        self.counts["used"+str(used.bit_count())] += 1
            # Even each individual mismatch vector has the same scalar effect.
            unit = (F(1,4), 0, 0, F(1,4))
            assert all(effect(group) == unit for group in bins)
            self.counts["nodes"] += 1
            # On initialized work, W S_init W^* S_good W has good amplitude
            # multiplied by -2, and discarded amplitude multiplied by zero.
            result = [(out, op, 4*p) for out, op, p in bins[0]]
        assert effect(result) == I
        self.memo[key] = result
        return result
