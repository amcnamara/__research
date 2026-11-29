"""Finite checks for one-key extensions of deterministic promise separators."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_two_oracle_worlds_for_native_estimation import native_images, qbf


def acceptance(code):
    """H, a three-qubit phase table, H, then test zero or its complement."""
    phase = [1 - 2 * ((code >> j) & 1) for j in range(8)]
    amplitudes = [
        sum(sign * (-1) ** ((output & j).bit_count() & 1) for j, sign in enumerate(phase))
        for output in range(8)
    ]
    assert sum(a * a for a in amplitudes) == 64
    at_zero = Fraction(amplitudes[0] ** 2, 64)
    assert at_zero == Fraction((8 - 2 * (code & 255).bit_count()) ** 2, 64)
    return 1 - at_zero if code & 256 else at_zero


def marked(exceptions, word):
    return exceptions.get(len(word), "0" * len(word)) == word


def trial(machine, word, keys):
    trace = []
    state = machine

    def read(address):
        answer = marked(keys, address)
        trace.append((address, answer))
        return int(answer)

    length = len(word)
    for address in ("1" + word, "0" * (length + 1), "1" + word[:-1] + "1"):
        state = 3 * state + read(address)
    for step in range(3 + machine % 7):
        size = (length + 3) if step == 0 else 1 + (state % (length + 3))
        if step % 3 == 1:
            address = "0" * size
        else:
            address = format((state * 5 + step) % (1 << size), f"0{size}b")
        answer = read(address)
        base = qbf(((state >> 2) & 1, (state >> 3) & 1), state & 15)
        state = (19 * state + 3 * answer + 5 * int(base) + step) % 997
    return bool((state + machine) & 1), tuple(trace)


def persistent_diagonals(stats):
    laws = [acceptance(code) for code in range(512)]
    assert {p for p in laws if Fraction(1, 3) < p < Fraction(2, 3)}
    threshold = lambda p: p >= Fraction(2, 3)
    keys = {}
    cutoff = 10
    history = []
    for stage in range(28):
        size = cutoff + 1
        machine = 11 + 13 * stage
        for code, probability in enumerate(laws):
            if Fraction(1, 3) < probability < Fraction(2, 3):
                continue
            word = format(code, "09b").ljust(size, "0")
            candidate = "1" + word
            hypothetical = {**keys, len(candidate): candidate}
            output, transcript = trial(machine, word, hypothetical)
            stats["provisional promised circuit simulations"] += 1
            if output != threshold(probability):
                keys = hypothetical
                cutoff = max(len(candidate), *(len(a) for a, _ in transcript))
                history.append((machine, word, output, transcript))
                break
        else:
            raise AssertionError("finite candidate bank did not defeat this machine")

    assert len(keys) == len(history)
    for machine, word, output, transcript in history:
        assert trial(machine, word, keys) == (output, transcript)
        assert marked(keys, "1" + word)
        assert output != threshold(laws[int(word[:9], 2)])
        stats["completed persistent stages"] += 1
        stats["unchanged side and key answers"] += len(transcript)
    for size in range(cutoff + 4):
        key = keys.get(size, "0" * size)
        assert marked(keys, key)
        if size:
            neighbor = key[:-1] + str(1 - int(key[-1]))
            assert not marked(keys, neighbor)
        stats["one-key layers including frozen gaps"] += 1
    for distance in range(12):
        for code, p in enumerate(laws):
            word = format(code, "09b").ljust(cutoff + 5 + distance, "0")
            active = marked(keys, "1" + word)
            assert not active
            assert (p if active else 0) <= Fraction(1, 3)
            if Fraction(1, 3) < p < Fraction(2, 3):
                changed = {**keys, len(word) + 1: "1" + word}
                assert marked(changed, "1" + word)
                assert Fraction(1, 3) < p < Fraction(2, 3)
                stats["intermediate probabilities exposed by changing a key"] += 1


def padding(stats):
    # N_i(k) is the length before the leading membership-query tag.
    for stage in range(1, 14):
        last = -1
        for bits in range(1, 152):
            size = 2 * bits + 1 + (bits + 2) ** stage
            assert size > last and bits ** stage < size
            last = size
            if bits <= 4 and stage <= 4:
                for data in product("01", repeat=bits):
                    raw = "".join(data)
                    word = "1" * bits + "0" + raw + "0" * (bits + 2) ** stage
                    boundary = word.index("0")
                    assert len(word) == size
                    assert word[boundary + 1:2 * boundary + 1] == raw
                    stats["literal padded program decodings"] += 1
            stats["stage-specific padding bounds"] += 1


def filtered_native(stats):
    samples = []
    for bits, table in ((2, 0), (2, 15), (3, 15), (3, 253), (4, 21845), (4, 65535)):
        word = "0" * bits
        for flag in (False, True):
            keys = {bits + 1: "1" + word} if flag else {}
            if flag and 0 < table.bit_count() < (3 * (1 << bits) // 4):
                continue
            value = table if marked(keys, "1" + word) else 0
            expected = Fraction(value.bit_count(), 1 << bits)
            assert expected == 0 or expected >= Fraction(3, 4)
            samples.append((bits, value))
            stats["publicly filtered density promises"] += 1
    native_images(samples, stats)


def main():
    stats = Counter()
    persistent_diagonals(stats)
    padding(stats)
    filtered_native(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
