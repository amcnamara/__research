"""Enumerate the uniform fallback's bit transcripts and its phase cost bounds."""

from collections import Counter
from fractions import Fraction
from itertools import product

from padded_old_marginals import uniform_fallback_draw


class BitTape:
    def __init__(self, word, length):
        self.word = word
        self.length = length
        self.used = 0

    def getrandbits(self, count):
        assert self.used + count <= self.length
        bits = (self.word >> self.used) & ((1 << count) - 1)
        self.used += count
        return bits


def transcripts():
    cases = 0
    for p in range(1, 7):
        ids = tuple(11 + 7*i for i in range(p))
        counts = Counter()
        for transcript in range(1 << (2*p)):
            tape = BitTape(transcript, 2*p)
            calls = []

            def supplied(rng):
                assert rng is tape
                calls.append(1)
                return dict.fromkeys(ids, 1)

            result = uniform_fallback_draw(ids, supplied, tape)
            counts[tuple(result.values())] += 1
            assert tuple(result) == ids
            assert tape.used == (p if calls else 2*p)
            assert len(calls) == int(transcript % (1 << p) != 0)
            cases += 1
        assert len(counts) == 1 << p
        for bits in product(range(2), repeat=p):
            expected = 1 + ((1 << (2*p)) - (1 << p)) * all(bits)
            assert counts[bits] == expected
    return cases


def normalize(weights):
    weights = tuple(weights)
    return tuple(Fraction(w, sum(weights)) for w in weights)


def mix(a, b, mass):
    return tuple((1-mass)*x + mass*y for x, y in zip(a, b))


def costs(target, proposal):
    ratios = [p/q for p, q in zip(target, proposal)]
    return max(ratios), sum(p*r for p, r in zip(target, ratios))


def phase_bounds():
    cases = 0
    for p in (1, 2, 4, 6):
        n = 4*p
        size = 1 << p
        flat = (Fraction(1, size),)*size
        passive = normalize(range(1, size+1))
        active = tuple(reversed(passive))
        padded_passive = normalize(w*(1+j % 3) for j, w in enumerate(passive))
        padded_active = normalize(w*(2 if j % 2 else 1) for j, w in enumerate(active))
        span = max(costs(padded_passive, passive)[0], costs(padded_active, active)[0])
        rare = Fraction(1, 1 << (4*n))
        for no, w, wp in ((True, rare/8, rare), (False, 1-rare, 1-rare/8)):
            old = mix(passive, active, w)
            target = mix(padded_passive, padded_active, wp)
            for supplied in (old, flat, normalize(32**j for j in range(size))):
                supplied_max, supplied_c = costs(old, supplied)
                for s in (Fraction(1, size), Fraction(1, size**4)):
                    proposal = mix(supplied, flat, s)
                    actual_max, actual_c = costs(target, proposal)
                    if no:
                        assert wp*size/s <= 1
                        assert actual_max <= max(span*supplied_max/(1-s), wp*size/s)
                        assert actual_c <= (span**2*supplied_c/(1-s)
                                            + wp**2*size/s*sum(z*z for z in padded_active))
                    else:
                        assert actual_max <= 2*span*supplied_max/(1-s)
                        assert actual_c <= 4*span**2*supplied_c/(1-s)
                    cases += 1
    return cases


if __name__ == "__main__":
    print(f"{transcripts():,} exact fair-bit transcripts and {phase_bounds()} phase cost comparisons.")
