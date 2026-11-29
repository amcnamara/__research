"""Enumerate full planted-corner transcripts, invisible errors and their color-class laws."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random

from coherent_corner_queries_on_a_planted_source import local_word, planted_corner


def public_frame(scopes, q, seed):
    """Permute row addresses, local positions and corners, then apply a site-sign gauge."""
    rng = Random(seed)
    gauge = rng.randrange(1 << q)
    rows = []
    for scope in scopes:
        sites = tuple(rng.sample(scope, 3))
        parity = rng.randrange(2)
        order = [value for value in range(8) if value.bit_count() % 2 == parity]
        rng.shuffle(order)
        offset = local_word(gauge, sites)
        rows.append((sites, tuple(corner ^ offset for corner in order)))
    rng.shuffle(rows)
    return rows


def color_classes(scopes, q):
    neighbors = {site: {site} for site in range(1, q + 1)}
    assert all(len(set(left) & set(right)) <= 1 for left, right in combinations(scopes, 2))
    for scope in scopes:
        assert len(set(scope)) == 3
        for site in scope:
            neighbors[site].update(scope)
    classes = []
    for site in neighbors:
        for group in classes:
            if all(neighbors[site].isdisjoint(neighbors[other]) for other in group):
                group.append(site)
                break
        else:
            classes.append([site])
    return classes


def full_records(rows, q):
    transcripts, invisible = [], []
    fibers = defaultdict(list)
    for word in range(1 << q):
        mask = (1 << q) - 1
        answers = []
        for scope, order in rows:
            local = local_word(word, scope)
            answers.append(planted_corner(order, local))
            difference = order[0] ^ local
            for position, site in enumerate(scope):
                if difference & (7 ^ (1 << position)) == 0:
                    mask &= ~(1 << (site - 1))
        transcript = tuple(answers)
        fibers[transcript].append(word)
        transcripts.append(transcript)
        invisible.append(mask)
    return fibers, transcripts, invisible


def conditional_cubes(fibers, invisible, masks):
    """Check the whole remaining cube, which covers every transcript-dependent guess."""
    cells = nonsingletons = 0
    for words in fibers.values():
        for mask in masks:
            by_exterior = defaultdict(list)
            for word in words:
                by_exterior[word & ~mask].append(word)
            for cell in by_exterior.values():
                first = cell[0]
                free = invisible[first] & mask
                assert all(invisible[word] & mask == free for word in cell)
                assert all((word ^ first) & ~free == 0 for word in cell)
                assert len(cell) == 1 << free.bit_count()
                cells += 1
                nonsingletons += len(cell) > 1
    return cells, nonsingletons


def check_frame(scopes, seed):
    q = max(max(scope) for scope in scopes)
    population = 1 << q
    degrees = Counter(site for scope in scopes for site in scope)
    rates = {site: Fraction(3, 4) ** degree / 2 for site, degree in degrees.items()}
    groups = color_classes(scopes, q)
    masks = [sum(1 << (site - 1) for site in group) for group in groups]
    colors = len(groups)
    assert colors <= 1 + 4 * max(degrees.values()) ** 2
    rows = public_frame(scopes, q, seed)
    fibers, transcripts, invisible = full_records(rows, q)

    for site, rate in rates.items():
        bit = 1 << (site - 1)
        genie_errors = 0
        for word, record in enumerate(transcripts):
            same_answer = record == transcripts[word ^ bit]
            assert same_answer == bool(invisible[word] & bit)
            # The genie sees this answer and every other bit. Each ambiguous pair
            # forces exactly one error for its best guess on the two fair words.
            genie_errors += same_answer and not (word & bit)
        assert Fraction(genie_errors, population) == rate
    cells, nonsingletons = conditional_cubes(fibers, invisible, masks)

    # Three joint estimators on the complete transcript. The cube check above
    # is independent of these choices; these tests also check the averaged law.
    rng = Random(seed + 91)
    rng_guesses = {}
    first_completion = {}
    bit_majority = {}
    for record, words in fibers.items():
        rng_guesses[record] = rng.randrange(population)
        first_completion[record] = words[0]
        bit_majority[record] = sum(
            1 << i for i in range(q) if 2 * sum((word >> i) & 1 for word in words) > len(words)
        )

    atom_checks = moment_checks = 0
    for guesses in (rng_guesses, first_completion, bit_majority):
        errors = [word ^ guesses[record] for word, record in enumerate(transcripts)]
        hidden_errors = [wrong & free for wrong, free in zip(errors, invisible)]
        for group, mask in zip(groups, masks):
            counts = Counter(wrong & mask for wrong in hidden_errors)
            for pattern in range(1 << len(group)):
                atom = sum(1 << (site - 1) for i, site in enumerate(group) if (pattern >> i) & 1)
                probability = prod(
                    rates[site] if (pattern >> i) & 1 else 1 - rates[site]
                    for i, site in enumerate(group)
                )
                assert counts[atom] == population * probability
                atom_checks += 1
        mean = Fraction(sum(wrong.bit_count() for wrong in errors), population)
        assert mean >= sum(rates.values())
        distances = Counter(wrong.bit_count() for wrong in errors)
        for z in (Fraction(1, 2), Fraction(2, 3)):
            moment = sum(count * z ** distance for distance, count in distances.items()) / population
            holder_product = prod(1 - p + p * z ** colors for p in rates.values())
            assert moment ** colors <= holder_product
            moment_checks += 1
    return population, len(fibers), cells, nonsingletons, atom_checks, moment_checks


def main():
    fano = [(1, 2, 3), (1, 4, 5), (1, 6, 7), (2, 4, 6),
            (2, 5, 7), (3, 4, 7), (3, 5, 6)]
    path = [(1, 2, 3), (3, 4, 5), (5, 6, 7), (7, 8, 9)]
    stars = [(1, 4, 5), (2, 6, 7), (2, 8, 9), (3, 10, 11), (3, 12, 13)]
    assert {1, 2, 3}.issubset(color_classes(stars, 13)[0])
    for name, scopes in (("Fano", fano), ("loose path", path), ("disjoint stars", stars)):
        results = [check_frame(scopes, seed) for seed in (13, 41, 86)]
        totals = tuple(map(sum, zip(*results)))
        assert totals[3] > 0
        print(name, "plants, transcripts, conditional fibers, nontrivial cubes, "
              "product atoms, Holder comparisons", totals)


if __name__ == "__main__":
    main()
