"""Finite disjoint-block simulation and both directions of generic forcing."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from random import Random

from certificates_for_robust_total_oracle_machines import simulate
from check_two_oracle_worlds_for_native_estimation import native_images


def words(size):
    return [frozenset(i for i in range(size) if mask >> i & 1) for mask in range(1 << size)]


def block_simulations(stats):
    rng = Random(91462)
    for size, tables in ((3, range(256)), (4, [rng.randrange(1 << 16) for _ in range(50)])):
        assignments = words(size)
        masks = {word: i for i, word in enumerate(assignments)}
        for table in tables:
            def decide(word):
                return bool((table >> masks[word]) & 1)

            sensitivity = max(sum(decide(x) != decide(x ^ {i}) for i in range(size))
                              for x in assignments)
            @cache
            def find_change(word, forbidden):
                # Prefer larger permissible witnesses to exercise the absence of a minimality test.
                for n in range(sensitivity, 0, -1):
                    for choice in combinations(sorted(set(range(size)) - forbidden), n):
                        block = frozenset(choice)
                        if decide(word ^ block) != decide(word):
                            return block
                return None

            @cache
            def pack(word, available):
                best = 0
                for block in assignments[1:]:
                    if block <= available and decide(word ^ block) != decide(word):
                        best = max(best, 1 + pack(word, available - block))
                return best

            bs = max(pack(x, frozenset(range(size))) for x in assignments)
            for true in assignments:
                answer, trace, certs = simulate(decide, find_change, true.__contains__)
                assert answer == decide(true)
                assert len(trace) == len(dict(trace)) <= sensitivity * bs * (bs + 1)
                assert all(decide(y) == answer for y in assignments
                           if all((i in y) == bit for i, bit in trace))
                stats["total-table simulators and final certificates"] += 1
                for ref, blocks, fixed in certs:
                    covered = frozenset().union(*blocks)
                    assert len(blocks) <= bs and all(len(b) <= sensitivity for b in blocks)
                    assert all(decide(y) for y in assignments if not (y ^ ref) & (fixed | covered))
                    assert all(not decide(ref ^ set(b)) for b in blocks)
                    stats["consistent positive completions and disjoint covers"] += 1
            for fixed in product((-1, 0, 1), repeat=size):
                possible = [x for x in assignments if all(bit == -1 or (j in x) == bool(bit)
                            for j, bit in enumerate(fixed))]
                forbidden = frozenset(j for j, bit in enumerate(fixed) if bit >= 0)
                base = possible[0]
                assert (find_change(base, forbidden) is not None) == any(
                    decide(other) != decide(base) for other in possible)
                stats["bounded base-search versus full subcube"] += 1


def phase_tables(stats):
    # A Hadamard phase-table experiment with a possible input-dependent constant override.
    inputs = [(mask, invert, override)
              for mask, invert, override in ((7, False, 0), (11, True, 8), (13, False, 1))]
    def probability(word, experiment):
        mask, invert, override = experiment
        if override and (word & override) == override:
            return F(1)
        sites = [i for i in range(4) if mask >> i & 1]
        signs = [1] + [1 - 2 * ((word >> i) & 1) for i in sites]
        at_zero = F(sum(signs) ** 2, 16)
        # Mix with a fair coin on one branch to create literal intermediate cases.
        if word & 2:
            at_zero = (1 + at_zero) / 2
        return 1 - at_zero if invert else at_zero
    probs = [[probability(word, experiment) for experiment in inputs] for word in range(16)]
    def bad(word, j):
        return F(1, 3) < probs[word][j] < F(2, 3)
    def compatible(fixed):
        return [x for x in range(16)
                if all(bit is None or (x >> j & 1) == bit for j, bit in enumerate(fixed))]
    for fixed in product((None, 0, 1), repeat=4):
        extensions = compatible(fixed)
        wrong = next(((word, j) for word in extensions for j in range(len(inputs))
                      if bad(word, j)), None)
        if wrong is None:
            assert all(not bad(word, j) for word in extensions for j in range(len(inputs)))
            stats["already uniformly gapped finite cones"] += 1
        else:
            word, j = wrong
            forced = list((word >> i) & 1 for i in range(4))
            for i, bit in enumerate(fixed):
                if bit is None:
                    candidate = forced.copy()
                    candidate[i] = None
                    if all(bad(y, j) for y in compatible(candidate)):
                        forced = candidate
            assert all(bad(y, j) for y in compatible(forced))
            assert all(old is None or old == new for old, new in zip(fixed, forced))
            stats["extensions forcing an actual quantum gap violation"] += 1
    for word, row in enumerate(probs):
        if any(F(1, 3) < x < F(2, 3) for x in row):
            continue
        fixed = [(word >> i) & 1 for i in range(4)]
        for i in range(4):
            trial = fixed.copy()
            trial[i] = None
            if all(not bad(y, j) for y in compatible(trial) for j in range(len(inputs))):
                fixed = trial
        assert word in compatible(fixed)
        stats["gapped actual words with a protecting cone"] += 1


def tagged_forcing(stats):
    sampled = []
    for prior_word in range(16):
        for machine in range(24):
            frozen = {(t, i): (prior_word >> (2 * t + i)) & 1
                      for t in range(2) for i in range(2)}
            for stage in range(4):
                tag = 1 + max(t for t, _ in frozen)
                queried_tag = (tag, tag + 1, 0)[machine % 3]
                site = (stage + machine) % 2
                query = (queried_tag, site)
                seen = frozen.setdefault(query, 0)
                answer = seen ^ ((machine >> 2) & 1) ^ (stage % 2)
                for a, b in product((0, 1), repeat=2):
                    if a ^ b == answer or any(
                        (tag, i) in frozen and frozen[tag, i] != val for i, val in enumerate((a, b))
                    ):
                        continue
                    frozen[tag, 0], frozen[tag, 1] = a, b
                    break
                else:
                    raise AssertionError("fresh two-bit slice should defeat one query")
                a, b = frozen[tag, 0], frozen[tag, 1]
                odd = ((-1) ** a - (-1) ** b) // 2
                assert odd ** 2 == (a ^ b) != answer
                assert frozen[query] == seen
                stats["fresh-tag coherent parity diagonals"] += 1
                if stage == 3 and machine < 2:
                    sampled.append((2, 15 if a ^ b else 0))
    native_images(sampled, stats)


def main():
    stats = Counter()
    block_simulations(stats)
    phase_tables(stats)
    tagged_forcing(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
