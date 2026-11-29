"""Independent finite controls for advice, products, and exact succinct SAT witnesses."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from indexed_clauses_for_total_oracle_search import native_bit, native_row, sizes, source_bit, source_row
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def product_controls(stats):
    # Valid names are positions carrying 1 or the all-zero certificate.
    width = 3
    words = tuple(product(range(2), repeat=width))
    blank = (-1,) * width

    @cache
    def stop(partial):
        extensions = [w for w in words if all(a < 0 or a == b for a, b in zip(partial, w))]
        possible = [sum(w[i] for w in extensions) for i in range(width)]
        possible.append(sum(not any(w) for w in extensions))
        return Fraction(max(possible), len(extensions))

    def fill(partial, j, bit):
        return partial[:j] + (bit,) + partial[j + 1:]

    @cache
    def joint(partials, caps):
        best = Fraction(1)
        for partial in partials:
            best *= stop(partial)
        for i, (partial, cap) in enumerate(zip(partials, caps)):
            if partial.count(-1) <= width - cap:
                continue
            for j, value in enumerate(partial):
                if value >= 0:
                    continue
                choices = [partials[:i] + (fill(partial, j, bit),) + partials[i + 1:]
                           for bit in range(2)]
                best = max(best, sum(joint(choice, caps) for choice in choices) / 2)
        if len(partials) > 1:
            factor = Fraction(1)
            for p, c in zip(partials, caps):
                factor *= joint((p,), (c,))
            assert factor == best
            stats["conditional joint decision-tree values"] += 1
        return best

    for caps in product((0, 1, 2), repeat=3):
        price = joint((blank,) * 3, caps)
        expected = Fraction(1)
        for cap in caps:
            expected *= 1 - Fraction(1, 2**(cap + 1))
        assert price == expected


def advice_controls(stats):
    words = list(product(range(4), repeat=4))
    for hits in range(1, 5):
        sets = []
        for advice in words:
            mask = sum(1 << i for i, word in enumerate(words)
                       if sum(x == y for x, y in zip(advice, word)) >= hits)
            sets.append(mask)
        best = 0
        for a, b in combinations(sets, 2):
            covered = (a | b).bit_count()
            assert covered * 4**hits <= 2 * len(words) * comb(4, hits)
            best = max(best, covered)
            stats["table-dependent one-bit advice comparisons"] += 1
        if hits >= 3:
            assert best == 2 * sets[0].bit_count() < len(words)

    # A measured branch may read a different challenge or a pre-existing tag.
    # Find one finite slice defeating every advice for each fixed outside bit.
    for seed, oldbit in product(range(12), range(2)):
        forced = None
        for table in words:
            successes = []
            for advice in range(2):
                total = 0
                for i in range(4):
                    for coin in (0, 1):
                        site = (i + seed + oldbit + coin) % 4
                        bit = (table[site] >> ((i + advice) % 2)) & 1
                        output = (seed + bit + 2 * coin + advice + oldbit) % 4
                        total += output == table[i]
                successes.append(total)
            if max(successes) <= 2:
                forced = (table, tuple(successes))
                break
        assert forced is not None
        for later in range(32):
            # Later coordinates are outside the table and the preserved old bit.
            answers = (*forced[0], oldbit, *(later >> j & 1 for j in range(5)))
            for advice, expected in enumerate(forced[1]):
                observed = 0
                for i, coin in product(range(4), range(2)):
                    receipt = answers[(i + seed + answers[4] + coin) % 4]
                    output = (seed + ((receipt >> ((i + advice) % 2)) & 1)
                              + 2 * coin + advice + answers[4]) % 4
                    observed += output == answers[i]
                assert observed == expected
                stats["finite extensions preserving all advice failures"] += 1


def raw_minimum(stats):
    for width in (3, 4):
        raw_sites, raw_rows = sizes(width)
        for name, status in product(range(1 << width), range(2)):
            block = [source_row(width, name * (width + 3) + i, lambda _: status)
                     for i in range(width + 3)]
            assert all(len(set(map(abs, row))) == 3 for row in block)
            masks = literal_masks(block)
            for candidate in range(1 << width):
                shift = width + name * (width + 2)
                losses = [loss(masks, candidate | (extra << shift))
                          for extra in range(1 << (width + 2))]
                assert min(losses) == int(candidate == name and not status)
                stats["independent local private assignments"] += len(losses)
        assert max(map(abs, source_row(width, raw_rows - 5, lambda _: True))) == raw_sites


def printed(stats):
    width = 3
    raw_sites, raw_rows = sizes(width)
    for validity in range(256):
        valid = lambda name: (validity >> name) & 1
        rows = [source_row(width, j, valid) for j in range(raw_rows)]
        raw_masks = literal_masks(rows)
        for candidate in range(8):
            enable = valid(candidate)
            word = sum(source_bit(width, candidate, i, enable) << (i - 1)
                       for i in range(1, raw_sites + 1))
            assert loss(raw_masks, word) == 1 - enable
            stats["literal ternary witness rows"] += raw_rows
        if validity not in (0, 1, 3, 18, 65, 126, 129, 178, 250, 255):
            continue
        for decorated in (False, True):
            _, last, blocks = print_native(rows, decorated)
            flat = [row for block in blocks for row in block]
            assert flat == [native_row(width, j, decorated, valid) for j in range(len(flat))]
            masks = literal_masks(flat)
            for candidate, anchor in product(range(8), range(2)):
                for enable in sorted({0, valid(candidate)}):
                    word = sum(source_bit(width, candidate, i, enable) << (i - 1)
                               for i in range(1, raw_sites + 1))
                    guide = lift_word(rows, word, decorated, anchor, False)
                    indexed = sum(native_bit(width, candidate, i, decorated, anchor, enable) << (i - 1)
                                  for i in range(1, last + 1))
                    assert indexed == guide and loss(masks, indexed) == 1 - enable
                    stats["complete native assignment bits"] += last
                    stats["literal native witness rows"] += len(flat)


def large_indices(stats):
    rng = Random(398130)
    for width in (17, 65, 257, 1024):
        _, rows = sizes(width)
        for _ in range(8):
            witness = rng.getrandbits(width)
            good = lambda name: name == witness or name % 17 == 0
            for decorated, anchor, enable in product((False, True), range(2), range(2)):
                checks = 25 if decorated else 19
                # Include every closing clause for the witness, where the
                # single failure of the all-disabled guide must be located.
                difficult = (witness * (width + 3) + width - 2) * checks
                indices = list(range(difficult, difficult + checks))
                indices.extend(rng.randrange(rows * checks) for _ in range(16))
                forced_loss = 0
                for j in dict.fromkeys(indices):
                    literals = native_row(width, j, decorated, good)
                    truth = [native_bit(width, witness, abs(x), decorated, anchor, enable) ^ (x < 0)
                             for x in literals]
                    if difficult <= j < difficult + checks:
                        forced_loss += not any(truth)
                    else:
                        assert any(truth)
                    stats["large binary-index native rows"] += 1
                assert forced_loss == 1 - enable


def main():
    stats = Counter()
    product_controls(stats)
    advice_controls(stats)
    raw_minimum(stats)
    printed(stats)
    large_indices(stats)
    for key, count in stats.items():
        print(f"{key}: {count:,}")


if __name__ == "__main__":
    main()
