"""Finite oracle extensions and their actual signed physical promise images."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from early_failed_rows_on_a_succinct_dense_ring import EarlyRing, failed_label
from succinct_signed_packets_for_circuit_acceptance import PacketRing


def qbf(prefix, truth):
    values = [bool(truth >> j & 1) for j in range(1 << len(prefix))]
    for universal in reversed(prefix):
        values = [(a and b) if universal else (a or b) for a, b in zip(values[::2], values[1::2])]
    return values[0]


def machine(seed, budget):
    def run(length, read):
        state = seed
        transcript = []
        for j in range(budget):
            level = length if j % 3 else length + (1 if state & 1 else -1)
            word = (29 * state + 7 * j) % (1 << level)
            answer = read(level, word)
            background = qbf(tuple((state >> i) & 1 for i in (1, 2, 3)), state % 256)
            transcript.append((level, word, answer, background))
            state = (41 * state + 13 * int(answer) + 5 * int(background) + 1) % 1021
        return bool((state ^ (seed >> 2)) & 1), transcript
    return run


def dense_extension(fixed, level, run):
    """Run on the blank free bits, freeze the transcript and oppose its answer on one fresh layer."""
    assert not any(n == level for n, _ in fixed)
    result = dict(fixed)
    def read(n, word):
        return result.setdefault((n, word), False)
    answer, transcript = run(level, read)
    for word in range(1<<level):
        result.setdefault((level, word), not answer)
    actual = run(level, lambda n, word: result[n, word])
    assert actual == (answer, transcript)
    return result, answer, transcript


def unique_extension(known, level, run):
    """Extend one-key layers while defeating a fixed machine on the first bit of the fresh key."""
    assert max(known, default=-1) < level
    keys = dict(known)
    for n in range(level):
        keys.setdefault(n, 0)
    blank = set()
    def read(n, word):
        if n < level:
            return keys[n] == word
        blank.add((n, word))
        return False
    answer, transcript = run(level, read)
    last = max([level]+[n for n, _ in blank])
    for n in range(level, last+1):
        values = range(1<<n)
        if n == level:
            begin = int(not answer) << (n-1)
            values = range(begin, begin+(1<<(n-1)))
        keys[n] = next(x for x in values if (n, x) not in blank)
    assert run(level, lambda n, word: keys[n] == word) == (answer, transcript)
    assert bool(keys[level] >> (level-1)) != answer
    return keys, transcript


def forcing(stats):
    rng = Random(762)
    samples = []
    fixed = {(1, 0): True, (2, 3): False}
    for level in range(3, 8):
        for seed in range(80):
            budget = 1+seed%((1<<level)//4)
            layer, says_dense, trace = dense_extension(fixed, level, machine(seed, budget))
            mask = sum(int(layer[level, y]) << y for y in range(1<<level))
            if says_dense:
                assert mask == 0
            else:
                assert mask.bit_count() >= (1<<level)-budget
            assert all(layer[k] == bit for k, bit in fixed.items())
            stats["fixed generic transcripts at empty or near-full completions"] += 1
            stats["preserved generic fact and background-query pairs"] += len(trace)
            if level <= 4 and seed < 6:
                samples.append((level, mask))
    keys = {0: 0}
    for stage in range(8):
        level = max(keys)+2
        budget = min(9, (1<<(level-1))-1)
        newer, trace = unique_extension(keys, level, machine(rng.randrange(1024), budget))
        assert all(newer[n] == x for n, x in keys.items())
        assert set(newer) == set(range(max(newer)+1))
        assert all(0 <= x < 1<<n for n, x in newer.items())
        keys = newer
        stats["successive persistent one-key diagonal stages"] += 1
        stats["preserved unique-key transcript answers"] += len(trace)
        if level <= 5:
            samples.append((level, 1 << keys[level]))
    return samples


def sharp_misses(stats):
    for k in range(1, 9):
        for holes in range(k):
            for queried in range(1<<k):
                completion = ((1 << k) - 1) ^ queried
                if queried.bit_count() > holes:
                    assert completion.bit_count() < k - holes
                else:
                    assert completion & queried == 0 and completion.bit_count() >= k - holes
                stats["finite near-full decision thresholds"] += 1


def native_images(samples, stats):
    for m, table in samples:
        k = 1 << m
        h = table.bit_count()
        for cls in (EarlyRing, PacketRing):
            ring = cls(m, lambda y: bool(table >> y & 1))
            source = [ring.source_row(j) for j in range(ring.rows)]
            for mode, width in (("raw", 1), ("bare", 19), ("decorated", 25)):
                if mode == "raw":
                    actual = [j for j, row in enumerate(source) if all(lit > 0 for lit in row)]
                else:
                    dec = mode == "decorated"
                    _, total, blocks = print_native(source, dec)
                    public = [0]+[ring.optimal_bit(i, dec, 0) for i in range(1, total+1)]
                    actual = [j*width+t for j, block in enumerate(blocks) for t, row in enumerate(block)
                              if not any(public[abs(lit)] == (lit > 0) for lit in row)]
                if cls is EarlyRing:
                    label = failed_label(k, mode)
                    assert actual.index(label)+1 == h+1
                    assert len(actual) == 3*k+1+h
                    if h >= k//2:
                        assert all(j//(8*width) < k for j in actual[:k//2])
                else:
                    assert F(64*width*len(actual), ring.rows*width)-7 == F(h, k)
                assert 32*len(actual) > 3*ring.rows
                stats["ordinary and native rows in the two oracle calibrations"] += width*ring.rows


def main():
    stats = Counter()
    samples = forcing(stats)
    sharp_misses(stats)
    native_images(samples, stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
