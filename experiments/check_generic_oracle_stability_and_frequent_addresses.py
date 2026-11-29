"""Finite controls for generic stability and deterministic covers of frequent addresses."""

from collections import Counter
from functools import cache
from itertools import product
from random import Random

from check_two_oracle_worlds_for_native_estimation import native_images


@cache
def histograms(size, alphabet):
    if alphabet == 1:
        return ((size,),)
    return tuple((k, *tail) for k in range(size+1)
                 for tail in histograms(size-k, alphabet-1))


def exact_cost(stats):
    for rows in range(1, 9):
        for alphabet in range(2, 6):
            for threshold in range(1, rows+1):
                budgets = [None] * alphabet
                for d in range(rows+1):
                    worst = 0
                    for seen in histograms(d, alphabet):
                        feasible = [i for i in range(alphabet) if any(
                            seen[i] + rest[i] >= threshold for rest in histograms(rows-d, alphabet))]
                        assert feasible == [i for i in range(alphabet) if seen[i] + rows-d >= threshold]
                        worst = max(worst, len(feasible))
                        stats["observed histograms versus all row completions"] += 1
                    for capacity in range(1, alphabet):
                        if worst <= capacity and budgets[capacity] is None:
                            budgets[capacity] = d
                for capacity in range(1, alphabet):
                    if rows >= (capacity+1)*threshold:
                        assert budgets[capacity] is None
                    else:
                        bad_rows = rows - threshold
                        assert budgets[capacity] == bad_rows + bad_rows//capacity + 1
                    stats["exact minimum deterministic row-read budgets"] += 1


def forced_hidden_labels(stats):
    rng = Random(681432)
    native = []
    for bits in range(5, 12):
        rows = 1 << bits
        for trial in range(36):
            seen = {}
            earlier = {(rows//2, j): rng.randrange(2) for j in range(bits)}
            def program(query):
                state = trial + bits
                trace = []
                for step in range(1 + trial % (rows//8)):
                    state = (state*117+89+step) % (rows*bits)
                    location = divmod(state, bits)
                    tag = int(step % 4 != 1)
                    answer = query(tag, location)
                    trace.append((tag, location, answer))
                    state ^= answer * (rows//2)
                return {(state + 17*k + 13*k*k) % rows for k in range(1+trial%7)}, trace

            def provisional(tag, location):
                if not tag:
                    return earlier.get(location, 0)
                return seen.setdefault(location, (trial ^ location[1] ^ location[0]) & 1)

            printed, transcript = program(provisional)
            target = next(z for z in range(rows-1, -1, -1) if z not in printed)
            final = [target]*rows
            for (r, j), bit in seen.items():
                final[r] = (final[r] & ~(1 << j)) | (bit << j)
            assert all((final[r] >> j & 1) == bit for (r, j), bit in seen.items())
            def extension(tag, location):
                r, j = location
                return (final[r] >> j & 1) if tag else earlier.get(location, 0)
            assert program(extension) == (printed, transcript)
            frequency = Counter(final)
            assert frequency[target] >= rows-len(seen) and 4*frequency[target] >= 3*rows
            assert target not in printed
            for public, data_seed in product((0, 1), range(4)):
                def actual_j(j):
                    return ((j * (1+2*data_seed)) ^ (j >> 2) ^ data_seed).bit_count() & 1
                numerator = 3*rows*public + sum(total*actual_j(j) for j, total in frequency.items())
                assert (3*numerator >= 8*rows) == bool(public)
                assert 3*numerator <= 4*rows or 3*numerator >= 8*rows
                stats["robust physical-address decisions with an omitted frequent site"] += 1
            if trial == 0:
                native.append((2, sum((((z ^ target).bit_count() & 1) << z) for z in range(4))))
            stats["finite list-producing transcripts preserved"] += 1
    native_images(native, stats)


def two_table_forcing(stats):
    for experiment in range(6):
        def unsafe(g, a):
            literal = ((a >> (experiment % 4)) ^ g ^ (a >> ((experiment+1) % 4))) & 1
            signs = [1 - 2*((a >> i ^ g >> ((experiment+i) % 3)) & 1) for i in range(4)]
            fourier = sum(signs)**2  # Zero-character probability times sixteen.
            volatile = (g ^ experiment).bit_count() % 3 == 1
            denominator = 32 if volatile else 64
            numerator = (16 if volatile else 48)*literal + fourier
            return denominator < 3*numerator < 2*denominator

        def extensions(pins):
            return [g for g in range(8) if all(v is None or v == (g >> j & 1)
                                                for j, v in enumerate(pins))]

        for pins in product((None, 0, 1), repeat=3):
            pair = next(((g, a) for g in extensions(pins) for a in range(16) if unsafe(g,a)), None)
            if pair is None:
                assert all(not unsafe(g, a) for g in extensions(pins) for a in range(16))
                stats["conditions protecting both tables simultaneously"] += 1
            else:
                g, a = pair
                stronger = [g >> i & 1 for i in range(3)]
                for j, old in enumerate(pins):
                    trial = stronger.copy()
                    trial[j] = old
                    if all(unsafe(h,a) for h in extensions(trial)):
                        stronger = trial
                assert g in extensions(stronger)
                assert all(unsafe(h,a) for h in extensions(stronger))
                stats["conditions forcing a fixed auxiliary witness of an ungapped output"] += 1
        for g in range(8):
            if any(unsafe(g,a) for a in range(16)):
                continue
            clamp = [g >> i & 1 for i in range(3)]
            for i in range(3):
                relaxed = clamp.copy()
                relaxed[i] = None
                if all(not unsafe(h,a) for h in extensions(relaxed) for a in range(16)):
                    clamp = relaxed
            for other, a in product(range(8), range(16)):
                combined = sum((other >> i & 1 if v is None else v) << i for i,v in enumerate(clamp))
                assert not unsafe(combined,a)
                stats["arbitrary replacements after clamping the generic coordinates"] += 1


def main():
    stats = Counter()
    exact_cost(stats)
    forced_hidden_labels(stats)
    two_table_forcing(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
