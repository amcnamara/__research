"""Exact worst-word menu prices for both numbered printers on a fractional cover."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

from check_sat_loss_at_five_row_junctions import literal_masks, print_native


# No eight failed-corner subcubes in this support partition the five-cube.
CLAUSES = (
    (-1, -2, 3), (1, -2, 3), (-1, 2, 4), (1, 2, 4),
    (-1, 4, -5), (1, 4, -5), (-2, -3, -5), (2, 3, 5),
    (-2, -4, -5), (-2, 4, 5), (2, -4, -5), (-3, -4, 5),
    (-3, 4, 5), (3, -4, 5),
)
LAW = tuple(Fraction(2 if row in ((2, -4, -5), (-3, -4, 5)) else 1, 16)
            for row in CLAUSES)


def bit(word, site):
    return word >> (site - 1) & 1


def false(row, word):
    return not any(bit(word, abs(lit)) ^ (lit < 0) for lit in row)


def fixture():
    corners = [sum(1 << x for x in range(32) if false(row, x)) for row in CLAUSES]
    assert max(Counter(tuple(map(abs, row)) for row in CLAUSES).values()) < 8
    assert {sum(false(row, x) for row in CLAUSES) for x in range(32)} == {1, 2}
    for x in range(32):
        assert sum(p for p, row in zip(LAW, CLAUSES) if false(row, x)) == Fraction(1, 8)
    counts = []
    for k in (7, 8):
        counts.append(sum(all(not (a & b) for a, b in combinations(old, 2))
                          for old in combinations(corners, k)))
    assert counts == [10, 0]
    return corners


def check_marginals(coupling, count):
    assert sum(coupling.values()) == 1
    for i in range(count):
        marginal = Counter()
        for rows, probability in coupling.items():
            marginal[rows[i]] += probability
        assert [marginal[r] for r in range(len(CLAUSES))] == list(LAW)


def opposite_couplings():
    incidence = defaultdict(list)
    pair_incidence = defaultdict(list)
    for index, row in enumerate(CLAUSES):
        for lit in row:
            incidence[lit].append(index)
        for a, b in combinations(row, 2):
            key = (abs(a), abs(b), (a < 0) ^ (b < 0))
            pair_incidence[key].append(index)
    for lit, indices in incidence.items():
        assert sum(LAW[r] for r in indices) == sum(LAW[r] for r in incidence[-lit])
    for (u, v, parity), indices in pair_incidence.items():
        assert sum(LAW[r] for r in indices) == sum(LAW[r] for r in pair_incidence[u, v, 1 ^ parity])

    pairs = Counter()
    agreed = Counter()
    for r, row in enumerate(CLAUSES):
        for lit in row:
            partners = incidence[-lit]
            mass = sum(LAW[s] for s in partners)
            for s in partners:
                pairs[r, s] += LAW[r] * LAW[s] / (3 * mass)
        for a, b in combinations(row, 2):
            opposite = not ((a < 0) ^ (b < 0))
            partners = pair_incidence[abs(a), abs(b), opposite]
            mass = sum(LAW[s] for s in partners)
            for s in partners:
                common, = (lit for lit in (a, b) if lit in CLAUSES[s])
                agreed[r, s, common] += LAW[r] * LAW[s] / (3 * mass)

    by_sign = defaultdict(list)
    for (r, s, common), p in agreed.items():
        assert p == agreed[s, r, common]
        by_sign[common].append(((r, s), p))
    quads = Counter()
    for lit, first in by_sign.items():
        second = by_sign[-lit]
        mass = sum(p for _, p in second)
        assert sum(p for _, p in first) == mass
        for left, lprob in first:
            for right, rprob in second:
                quads[left + right] += lprob * rprob / mass
    assert all(p == pairs[s, r] for (r, s), p in pairs.items())
    assert all(p == quads[c, d, a, b] for (a, b, c, d), p in quads.items())
    return (pairs, quads)


def unordered_menu(coupling, nrows, corners):
    check_marginals(coupling, nrows)
    menu = Counter()
    for rows, probability in coupling.items():
        assert len(set(rows)) == nrows
        assert all(not (corners[r] & corners[s]) for r, s in combinations(rows, 2))
        menu[tuple(sorted(rows))] += probability
    return menu


def numbered_block(rows, source, anchor, start, selected):
    """Score all private words in parallel, and extract actual local hard fills."""
    private = sorted({abs(lit) for row in rows for lit in row if abs(lit) > anchor})
    assert private == list(range(private[0], private[-1] + 1))
    cube_size = 1 << len(private)
    whole = (1 << cube_size) - 1
    # The columns are square waves in numerical private-word order.
    truth = {site: whole * bit(source, site) for site in range(1, anchor)}
    truth[anchor] = whole * start
    for j, site in enumerate(private):
        width = 1 << j
        truth[site] = (whole // ((1 << width) + 1)) << width
    local_failures = []
    for row in rows:
        failures = whole
        for lit in row:
            fails = truth[abs(lit)] if lit < 0 else whole ^ truth[abs(lit)]
            failures &= fails
        local_failures.append(failures)

    def avoids(indices):
        result = whole
        for i in indices:
            result &= whole ^ local_failures[i]
        return result

    def example(mask):
        assert mask
        private_word = (mask & -mask).bit_length() - 1
        return private_word << (private[0] - 1)

    clean = avoids(range(len(rows)))
    if clean:
        choices = [(None, example(clean))]
    else:
        assert not avoids(selected)
        choices = []
        for i in selected:
            unique = local_failures[i] & avoids(j for j in range(len(rows)) if i != j)
            choices.append((i, example(unique)))
    return choices, cube_size * len(rows)


def price(size, hits, budget):
    return Fraction(comb(size, budget) - comb(size - hits, budget), comb(size, budget))


def check_mode(decorated, menus):
    anchor, last, blocks = print_native(CLAUSES, decorated)
    step = 7 if decorated else 5
    width = 3 * step + 4
    assert anchor == 6 and len({len(b) for b in blocks}) == 1 and len(blocks[0]) == width
    oriented = [(a, step + a, 2 * step + a, 3 * step + a, 3 * step + 2 + a)
                for a in (0, 1)]
    decisive = set(oriented[0]) | set(oriented[1])
    assert len(decisive) == 10
    all_masks = literal_masks([row for block in blocks for row in block])
    cache = {}
    exhaustive_scores = 0
    source_masks = [sum(1 << (abs(lit) - 1) for lit in row) for row in CLAUSES]
    for r, block in enumerate(blocks):
        for source in range(32):
            if source & source_masks[r] != source:
                continue
            for a in (0, 1):
                choices, count = numbered_block(block, source, anchor, a, oriented[a])
                is_false = false(CLAUSES[r], source)
                assert len(choices) == (5 if is_false else 1)
                assert all((i is not None) == is_false for i, _ in choices)
                cache[r, source, a] = choices
                exhaustive_scores += count

    # Under the adversary, each false block has one uniform genuine failed address.
    # Assemble and rescore complete words, leaving a single shared anchor.
    address_mass = Counter()
    completed = 0
    for source in range(32):
        for a in (0, 1):
            choices = [cache[r, source & smask, a] for r, smask in enumerate(source_masks)]
            probability = Fraction(1, 64 * prod(map(len, choices)))
            for fills in product(*choices):
                word = source | (a << (anchor - 1))
                wanted = set()
                for r, (local, private_word) in enumerate(fills):
                    word |= private_word
                    if local is not None:
                        wanted.add(r * width + local)
                assert word.bit_length() <= last
                failures = {i for i, (pos, neg) in enumerate(all_masks)
                            if (pos & word) == 0 and (neg & word) == neg}
                assert failures == wanted
                for i in failures:
                    address_mass[i] += probability
                completed += 1
    assert all(address_mass[i] == (Fraction(1, 80) if i % width in decisive else 0)
               for i in range(len(all_masks)))

    budgets_checked = 0
    for nrows, menu in menus:
        size = 10 * nrows
        for chosen in menu:
            addresses = {r * width + i for r in chosen for i in decisive}
            assert len(addresses) == size
        for source in range(32):
            for a in (0, 1):
                minimum = [int(len(cache[r, source & smask, a]) == 5)
                           for r, smask in enumerate(source_masks)]
                # Any private completion has at least these blockwise hits among
                # its ten addresses. The extracted fills attain all minima jointly.
                law = Counter()
                for chosen, probability in menu.items():
                    law[sum(minimum[r] for r in chosen)] += probability
                assert law == {0: 1 - Fraction(nrows, 8), 1: Fraction(nrows, 8)}
                for budget in range(1, size + 1):
                    success = sum(p * price(size, hits, budget) for hits, p in law.items())
                    assert success == Fraction(budget, 80)
                    budgets_checked += 1
    return exhaustive_scores, completed, len(all_masks), budgets_checked


def main():
    corners = fixture()
    menus = []
    for nrows, coupling in zip((2, 4), opposite_couplings()):
        menu = unordered_menu(coupling, nrows, corners)
        menus.append((nrows, menu))
        print(nrows, 'ordered and unordered positive menu masses', len(coupling), len(menu))
    for decorated in (False, True):
        print('decorated', decorated, 'literal row scores, full adversary words, '
              'numbered addresses, exact budget tests', *check_mode(decorated, menus))


if __name__ == '__main__':
    main()
