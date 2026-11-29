"""Test transcript-based witness recovery on full Boolean completion cubes."""

from collections import Counter
from fractions import Fraction
from itertools import product

from local_row_samples_for_verified_search import (
    checked_leaves, collect_rows, decode_policy, force_name, residual_policy)


def read_word(word):
    return lambda i: word >> i & 1


def observations(mask, table, width):
    return {i: table >> i & 1 for i in range(width) if mask >> i & 1}


def finite_cube(stats):
    width = 3
    tables = tuple(range(1 << width))
    for table in tables:
        for variant in range(3):
            paths = []
            for start in range(width):
                a = table >> start & 1
                second = (start + variant + a) % width
                paths.append((1 << start) | (1 << second))
            union_laws = [Counter({0: 1})]
            for r in range(1, 5):
                law = Counter()
                for known, weight in union_laws[-1].items():
                    for path in paths:
                        law[known | path] += weight
                union_laws.append(law)
            for truth in range(1, 255):
                if not truth >> table & 1:
                    continue
                rejecting = [z for z in tables if not truth >> z & 1]
                difference = [table ^ z for z in rejecting]
                hits = [sum(bool(path & delta) for path in paths) for delta in difference]
                minimum_hits = min(hits)
                assert minimum_hits > 0
                heavy = sum(1 << i for i in range(width)
                            if width * sum(path >> i & 1 for path in paths) >= minimum_hits)
                assert all(heavy & delta for delta in difference)
                for r, law in enumerate(union_laws):
                    failed = sum(weight for known, weight in law.items()
                                 if any(not known & delta for delta in difference))
                    assert failed <= sum((len(paths) - h)**r for h in hits)
                    assert failed <= len(rejecting) * (len(paths) - minimum_hits)**r
                    stats["complete cube and sample-tail comparisons"] += 1


def routed(seed, read):
    first = 1 + seed % 5
    a = read(first)
    second = 1 + (first + 2 * a + seed // 5) % 5
    return (first, a), (second, read(second))


def valid(name, read):
    head, sign = name
    if head != read(0):
        return False
    hits = 0
    pending = list(range(1, 6))
    while pending and hits < 2:
        site = pending.pop(0 if hits == 0 else -1)
        hits += read(site) == sign
    return hits >= 2


def private_decoder(stats):
    names = tuple(product(range(2), repeat=2))
    domain = tuple(range(6))
    seeds = range(10)
    for table in range(64):
        read = read_word(table)
        reference = (table >> 1).bit_count() >= 3
        protected = lambda ask: valid((ask(0), reference), ask)
        leaves = [path for value, path in checked_leaves(protected, {}) if not value]
        masks = []
        for seed in seeds:
            receipt = collect_rows([seed], routed, read)
            masks.append(sum(1 << i for i in receipt))
        misses = []
        for path in leaves:
            delta = sum(1 << i for i, a in path.items() if a != read(i))
            other = table ^ delta
            assert not protected(read_word(other))
            actual = sum(routed(seed, read) != routed(seed, read_word(other)) for seed in seeds)
            assert actual == sum(bool(mask & delta) for mask in masks) >= 4
            misses.append(len(seeds) - actual)
            stats["rejecting path edits and coupled row histories"] += 1

        possible = {}
        for mask in range(0, 64, 2):
            partial = observations(mask, table, 6)
            # All compatible tables leave the hidden first output bit free.
            assert force_name(partial, names, valid) is None
            policy = residual_policy(domain, partial, names, valid, 1)
            possible[mask] = policy is not None
            for other in range(64):
                if (other ^ table) & mask:
                    continue
                if policy is not None:
                    assert valid(decode_policy(policy, read_word(other)), read_word(other))
                    stats["verified residual decoder completions"] += 1
        law = Counter({0: 1})
        for r in range(7):
            failures = sum(w for mask, w in law.items() if not possible[mask])
            assert failures <= sum(x**r for x in misses)
            stats["adaptive auxiliary-decoder tail bounds"] += 1
            revised = Counter()
            for mask, weight in law.items():
                for row in masks:
                    revised[mask | row] += weight
            law = revised


def sample_lower(stats):
    # An admissible private word z carries its majority sign. The printed test
    # compares a uniformly sampled z bit to the corresponding table bit, with
    # optional idle trials. A particular zero-completion cannot certify plus
    # until enough positive table sites are known.
    for width in range(4, 25, 4):
        need = width // 4
        for informative in (Fraction(1), Fraction(1, 2), Fraction(1, 4)):
            frontier = {0: Fraction(1)}
            for r in range(2 * width + 1):
                success = sum(w for seen, w in frontier.items() if seen >= need)
                assert success <= r * informative / need
                if r < need:
                    assert success == 0
                nxt = Counter()
                for seen, prob in frontier.items():
                    birth = informative * (width - seen) / width
                    nxt[seen] += prob * (1 - birth)
                    nxt[seen + 1] += prob * birth
                frontier = nxt
                stats["sample-only certificate lower bounds"] += 1
        if width <= 12:
            for word in range(1 << width):
                for sign in range(2):
                    ones = word.bit_count()
                    invalid = (ones if sign else width - ones) < need
                    if invalid:
                        distance = width // 2 - (ones if sign else width - ones)
                        assert distance >= width // 4
                        stats["perfect-completeness margin controls"] += 1


def selected_native(stats):
    from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
    from indexed_clauses_for_total_oracle_search import sizes, source_bit, source_row
    from zero_loss_moments_on_the_printed_five_row_source import lift_word

    width = 3
    sites, row_count = sizes(width)
    for table in range(8):
        name = table
        # Sections for a singleton admissible name make the row-sensitivity
        # test literal on the predecessor's proper ternary input.
        valid_before = lambda u: u == name or u == (name ^ 1)
        valid_after = lambda u: u == (name ^ 1)
        before = [source_row(width, j, valid_before) for j in range(row_count)]
        after = [source_row(width, j, valid_after) for j in range(row_count)]
        assert sum(a != b for a, b in zip(before, after)) == 4
        word = sum(source_bit(width, name, i, True) << (i - 1)
                   for i in range(1, sites + 1))
        for decorated, anchor in product((False, True), range(2)):
            full = lift_word(before, word, decorated, anchor, False)
            printed = []
            for rows in (before, after):
                _, _, blocks = print_native(rows, decorated)
                printed.append([r for block in blocks for r in block])
            original, perturbed = printed
            failures = loss(literal_masks(perturbed), full)
            changed = sum(a != b for a, b in zip(original, perturbed))
            assert loss(literal_masks(original), full) == 0 and 1 <= failures <= changed
            stats["actual native rows before and after one truth-table edit"] += 2 * len(original)


def main():
    stats = Counter()
    finite_cube(stats)
    private_decoder(stats)
    sample_lower(stats)
    selected_native(stats)
    for label, count in stats.items():
        print(f"{label}: {count:,}")


if __name__ == "__main__":
    main()
