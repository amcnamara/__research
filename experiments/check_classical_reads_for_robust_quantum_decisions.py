"""Check forcing transcripts, actual coherent prequery laws, and the promise boundary."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from random import Random

from classical_reads_for_robust_quantum_decisions import prefix_list, sample_list, simulate
from check_two_oracle_worlds_for_native_estimation import native_images


def mask_of(sites):
    return sum(1 << i for i in sites)


def mixed_certificates(stats):
    size = 3
    words = range(1 << size)
    for table in range(256):
        def bit(w):
            return table >> w & 1

        @cache
        def packing(v, available):
            blocks = [m for m in words if m and m & available == m and bit(v ^ m) != bit(v)]
            return max((1 + packing(v, available ^ m) for m in blocks), default=0)

        def covers(v):
            return [m for m in words if all(bit(y) == bit(v) for y in words if not (y ^ v) & m)]

        minimal = {v: min(covers(v), key=lambda m: (m.bit_count(), m)) for v in words}
        bound = max(packing(v, 7) for v in words)
        for gauge, true in product(words, repeat=2):
            def decisions(ref):
                return bit(mask_of(ref) ^ gauge)

            def cover(ref):
                sites = minimal[mask_of(ref) ^ gauge]
                return [i for i in range(size) if sites >> i & 1]

            answer, trace, rounds = simulate(decisions, cover, lambda i: true >> i & 1, bound)
            assert answer == bit(true ^ gauge)
            assert len(trace) == len(dict(trace)) and len(rounds) <= 2 * bound + 1
            final_pins = mask_of(i for i, _ in trace)
            assert all(bit(y ^ gauge) == answer for y in words if not (y ^ true) & final_pins)
            fixed = 0
            previous = []
            for ref, sign, sites, disagreements in rounds:
                mask = mask_of(sites)
                assert not fixed & mask and not (mask_of(ref) ^ true) & fixed
                fixed |= mask
                if disagreements:
                    previous.append((sign, mask_of(disagreements)))
                for y in words:
                    if (y ^ true) & fixed:
                        continue
                    opposite = [b for s, b in previous if s != bit(y ^ gauge)]
                    assert all(bit((y ^ b) ^ gauge) != bit(y ^ gauge) for b in opposite)
                    assert all(not (i & j) for i, j in combinations(opposite, 2))
                    assert len(opposite) <= packing(y ^ gauge, 7)
                    stats["compatible words and disjoint failed-round blocks"] += 1
            stats["exhaustive signed transcripts"] += 1
            stats["transcripts with failed certificates of both signs"] += len({s for s, _ in previous}) == 2


def phase_pair(weights, sites, word):
    signs = [1 - 2 * (word >> i & 1) for i in sites]
    return [weights * F((signs[0] + (-1)**b * signs[1])**2, 4) for b in (0, 1)]


def tree_law(word, layers):
    """Uniform phase query on two sites, Hadamard, then choose the next pair coherently."""
    histories = {0: F(1)}
    laws = []
    visited = []
    for level in layers:
        prob = Counter()
        next_histories = {}
        for h, mass in histories.items():
            pair = level[h]
            for site in pair:
                prob[site] += mass / 2
            for b, weight in enumerate(phase_pair(mass, pair, word)):
                if weight:
                    next_histories[2*h+b] = weight
        laws.append(prob)
        visited.append(tuple(prob))
        histories = next_histories
    # The history registers remain live to the final measurement.
    value = sum(p for h, p in histories.items() if h.bit_count() % 2)
    assert value in (0, 1) and all(sum(prob.values()) == 1 for prob in laws)
    return int(value), laws, visited


def coherent_tests(stats):
    rng = Random(791824)
    layers = [((0, 1),), ((2, 3), (4, 5)), ((1, 6), (2, 6), (3, 7), (6, 7))]
    examples = []
    for depth, size in ((2, 6), (3, 8)):
        slots = 1 << (depth-1).bit_length()
        space = range(1 << size)
        laws = [tree_law(w, layers[:depth]) for w in space]
        bits = [law[0] for law in laws]
        for v, (_, measures, _) in enumerate(laws):
            minimal_blocks = []
            for difference in sorted(space, key=int.bit_count):
                if bits[v] == bits[v ^ difference] or any(b & difference == b for b in minimal_blocks):
                    continue
                minimal_blocks.append(difference)
                weighted = [sum(F(3, 4*slots) * mass.get(i, 0) for mass in measures)
                            for i in range(size) if difference >> i & 1]
                assert sum(weighted) >= F(1, 72*depth**2)
                assert max(weighted) >= F(1, 2592*depth**4)
                stats["coherent reference blocks with a heavy site"] += 1

        for true in space:
            names = list(range(size))
            width = 8 + true % 6
            addresses = sorted(rng.sample(range(1 << (width-1)), size))
            by_name = dict(zip(addresses, names))

            def logical_word(ref):
                return mask_of(by_name[s] for s in ref if s in by_name)

            def read(site):
                if site in by_name:
                    return true >> by_name[site] & 1
                return (site ^ (site >> 1)).bit_count() & 1

            def decide(ref):
                return bits[logical_word(ref)]

            def covered(ref):
                w = logical_word(ref)
                _, measures, visited = laws[w]
                total = Counter()
                for p in measures:
                    for i, probability in p.items():
                        total[addresses[i]] += F(3, 4*slots) * probability

                def retain(prefix, length):
                    shift = width - length
                    mass = sum(p for s, p in total.items() if s >> shift == prefix)
                    if prefix >> (length-1):
                        mass += F(1, 4 * slots * (1 << (length-1)))
                    # Arbitrary answers between the two promised cutoffs are allowed.
                    if mass >= F(1, 32):
                        return True
                    if mass <= F(1, 64):
                        return False
                    return (prefix + true + length) % 2 == 0

                deterministic = prefix_list(width, retain)
                assert len(deterministic) <= 64
                assert all(s in deterministic for s, p in total.items() if p >= F(1, 32))
                if true % 8:
                    return deterministic

                def draw():
                    slot = rng.randrange(slots)
                    if rng.randrange(4) == 0:
                        return rng.randrange(1 << (width-1), 1 << width) if slot == 0 else None
                    return addresses[rng.choice(visited[slot])] if slot < depth else None

                sampled = sample_list(draw, 1536, 32)
                assert len(sampled) <= 64
                assert all(s in sampled for s, p in total.items() if p >= F(1, 32))
                stats["measured reference addresses including null and diffuse slots"] += 1536
                return sampled

            answer, actual, rounds = simulate(decide, covered, read, 36*depth**2)
            assert answer == bits[true] and len(actual) == len(dict(actual))
            diffuse_size = 1 << (width - 1)
            amplitude = F(sum(1 - 2*read(site) for site in range(diffuse_size, 2*diffuse_size)),
                          diffuse_size)
            actual_accept = F(3, 4)*bits[true] + amplitude**2 / 4
            assert (actual_accept >= F(2, 3)) == answer and not F(1, 3) < actual_accept < F(2, 3)
            fixed = mask_of(by_name[s] for s, _ in actual if s in by_name)
            assert all(bits[z] == answer for z in space if not (z ^ true) & fixed)
            stats["adaptive phase-tree decisions on the actual table"] += 1
            stats["signed reference covers on phase-tree transcripts"] += len(rounds)
            if true % 64 == 0:
                examples.append((2, (true & 7) | (int(answer) << 3)))
    native_images(examples, stats)


def multiple_outputs(stats):
    rng = Random(12192)
    families = list(product(range(3), repeat=4))
    families.extend(tuple(rng.randrange(5) for _ in range(8)) for _ in range(175))
    for labels in families:
        words = range(len(labels))
        size = (len(labels)-1).bit_length()
        certs = [min((c for c in words if all(labels[w] == labels[y]
                      for y in words if not (w ^ y) & c)), key=int.bit_count) for w in words]

        @cache
        def bs(w, allowed):
            return max((1 + bs(w, allowed ^ m) for m in words if m and m & allowed == m
                        and labels[w ^ m] != labels[w]), default=0)

        bound = max(bs(w, len(labels)-1) for w in words)
        for gauge, true in product(words, repeat=2):
            def label(ref):
                return labels[mask_of(ref) ^ gauge]

            def cover(ref):
                return [i for i in range(size) if certs[mask_of(ref) ^ gauge] >> i & 1]

            value, trace, rounds = simulate(label, cover, lambda i: true >> i & 1, bound)
            fixed = mask_of(i for i, _ in trace)
            assert value == labels[true ^ gauge]
            assert all(labels[y ^ gauge] == value for y in words if not (y ^ true) & fixed)
            assert sum(sign != value for _, sign, _, _ in rounds) <= bound
            stats["transcripts forcing the whole distinguished string"] += 1

    for m in range(1, 10):
        for address in range(1 << m):
            zero = lambda i: (address >> i & 1) if i < m else 0
            one = lambda i: (address >> i & 1) if i < m else int(i == m + address)
            def pointer(f):
                return f(m + sum(f(i) << i for i in range(m)))
            assert pointer(zero) == 0 and pointer(one) == 1
            assert [i for i in range(m + (1 << m)) if zero(i) != one(i)] == [m + address]
            stats["two-round pointer pairs demanding distinct parallel addresses"] += 1


def parallel_and_promise(stats):
    rng = Random(3601)
    for q in range(1, 5):
        pair_choices = list(product((0, 1), repeat=q))
        for w in range(1 << (2*q)):
            phases = [(-1)**sum(w >> (2*j + s) & 1 for j, s in enumerate(choices))
                      for choices in pair_choices]
            for outcome in pair_choices:
                amplitude = sum(sign * (-1)**sum(a*b for a, b in zip(outcome, choices))
                                for choices, sign in zip(pair_choices, phases))
                expected = all(b == (((w >> (2*j)) ^ (w >> (2*j+1))) & 1)
                               for j, b in enumerate(outcome))
                assert amplitude**2 == expected * 4**q
                if expected:
                    assert sum(outcome) % 2 == w.bit_count() % 2
                stats["parallel coherent phase amplitudes"] += 1

        for _ in range(35):
            # Nonzero phase flags are listed, dummy slots and even multiplicities cancel.
            tuples = [tuple(rng.randrange(-1, 7) for _ in range(q)) for _ in range(9)]
            odd = [mask_of(i for i in range(7) if t.count(i)%2) for t in tuples]
            marginal = [F(sum(m >> i & 1 for m in odd), len(tuples)) for i in range(7)]
            assert sum(marginal) <= q
            for w in range(32):
                for i, p in enumerate(marginal):
                    overlap = F(sum((-1)**((w & m).bit_count() + ((w ^ (1 << i)) & m).bit_count())
                                    for m in odd), len(tuples))
                    assert overlap == 1 - 2*p
                    stats["parallel tuple neighbor overlaps with repeated sites"] += 1

    for m in (2, 3, 4):
        n = 1 << m
        for period in range(n):
            labels = [min(x, x ^ period) if period else x for x in range(n)]
            for y in range(n):
                numerator = sum(sum((-1)**((x & y).bit_count()) for x in range(n)
                                    if labels[x] == label)**2 for label in set(labels))
                expected = 1 if not period else 2 * int((y & period).bit_count()%2 == 0)
                assert numerator == n * expected
                stats["literal Fourier probabilities on promised functions"] += 1
        for d in range(min(5, n) + 1):
            for xs in combinations(range(n), d):
                differences = {x ^ y for x, y in combinations(xs, 2)}
                collided = [s for s in range(1, n)
                            if len({min(x, x ^ s) for x in xs}) < len(xs)]
                assert set(collided) == differences
                assert len(differences) <= d*(d-1)//2
                stats["classical query sets on random period slices"] += 1


def main():
    stats = Counter()
    mixed_certificates(stats)
    multiple_outputs(stats)
    coherent_tests(stats)
    parallel_and_promise(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
