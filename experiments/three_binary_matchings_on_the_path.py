"""Print three perfect binary matchings on 24-output edge parities.

The first parity of the guarded construction is 1 minus the SAT switch.
The table format is the same as scoring_two_binary_observation_layers.py.
"""

import argparse
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

from affine_path_uniform_filter import guarded
from reading_one_affine_path_syndrome import corner_clause, loss, physical_extension, truth
from scoring_two_binary_observation_layers import score


ALTERNATING = ((1, 0, 1, 0), (0, 1, 0, 1))
UNIFORM = ((0, 0, 0, 0), (1, 1, 1, 1))


def fixed_round_blocks(path, clause_count):
    """Return both fixed matchings as disjoint tables on named path edges."""
    if len(path) != 36 * clause_count or clause_count < 1:
        raise ValueError("Expect 36 path edges per signed triple")
    return [(path[i:i+4], ALTERNATING if i < 12*clause_count else UNIFORM)
            for i in range(0, len(path), 4)]


def fixed_truth_blocks(path, clauses, assignment):
    """Return named path tables for all three matchings at one old truth word.

    Supply the 36 edges per clause in encoder order. Bit v-1 of assignment
    gives the truth of positive variable v. The result feeds from_block_clauses.
    """
    if not clauses or len(path) != 36*len(clauses):
        raise ValueError("expected 36 ordered path edges per signed triple")
    if any(len(row) != 3 or any(type(v) is not int or not v for v in row) for row in clauses):
        raise ValueError("expected nonzero integer literals in each signed triple")
    if type(assignment) is not int or assignment < 0:
        raise ValueError("expected a nonnegative integer truth word")
    width = 12*len(clauses)
    baseline = encode(clauses, assignment, [None]*len(clauses))
    tables = [((path[i],), (((baseline >> i) & 1,),)) for i in range(width)]
    for j, row in enumerate(clauses):
        selections = [None] + [i for i, v in enumerate(row) if truth(v, assignment)]
        patterns = [tuple(int(i != selected) for i in range(3) for _ in range(4))
                    for selected in selections]
        start = width+12*j
        tables.append((path[start:start+12], patterns))
    tables.extend(((edge,), ((1,),)) for edge in path[2*width:])
    return tables


def matchings(clauses):
    """Accept nonempty signed triples, numbered with nonzero variable IDs."""
    if not clauses or any(len(row) != 3 or any(v == 0 for v in row) for row in clauses):
        raise ValueError("Supply a nonempty list of signed three-literal clauses")
    sites = 12 * len(clauses)
    first, second, contact = [], [], []
    occurrences = defaultdict(list)
    for base in range(0, 3 * sites, 4):
        mask = 6 if base < sites else 9
        first.extend([((base, base + 1), mask), ((base + 2, base + 3), mask)])
        second.extend([((base + 1, base + 2), mask), ((base + 3, base), mask)])
    for j, row in enumerate(clauses):
        for i, literal in enumerate(row):
            base = 12 * j + 4 * i
            occurrences[abs(literal)].append(base)
            choice = sites + base
            following_choice = sites + 12 * j + 4 * ((i + 1) % 3)
            pad = 2 * sites + base
            literal_site, spare = (base + 3, base + 2) if literal > 0 else (base + 2, base + 3)
            contact.extend([
                ((literal_site, choice), 14),
                ((choice + 1, following_choice + 2), 14),
                ((pad, pad + 2), 14),
                ((spare, pad + 1), 14),
                ((choice + 3, pad + 3), 14),
            ])
    for bases in occurrences.values():
        for base, successor in zip(bases, bases[1:] + bases[:1]):
            contact.append(((base, successor + 1), 14))
    return first, second, contact


def guarded_instance(rows):
    """Renumber old variables and ensure nontrivial occurrence cycles."""
    if not rows or any(len(row) != 3 or any(type(v) is not int or not v for v in row) for row in rows):
        raise ValueError("Expected a nonempty list of triples of signed nonzero integers")
    counts = Counter(abs(v) for row in rows for v in row)
    names = sorted(counts)
    labels = {name: i+1 for i, name in enumerate(names)}
    dense = [tuple(labels[abs(v)] if v > 0 else -labels[abs(v)] for v in row) for row in rows]
    copies = 32 if len(rows) % 32 or min(counts.values()) < 2 else 1
    dense *= copies
    return names, dense, guarded(dense, len(names), len(dense)//32)


def encode(clauses, assignment, selected):
    """Choose one true position per clause, or None to skip that clause."""
    if len(selected) != len(clauses):
        raise ValueError("Supply one selection per clause")
    sites = 12 * len(clauses)
    word = ((1 << sites) - 1) << (2 * sites)
    for j, (row, position) in enumerate(zip(clauses, selected)):
        if position is not None and (position not in range(3) or not truth(row[position], assignment)):
            raise ValueError("A selected position must be a true literal")
        for i, literal in enumerate(row):
            base = 12 * j + 4 * i
            word |= (10 if truth(abs(literal), assignment) else 5) << base
            if i != position:
                word |= 15 << (sites + base)
    return word


def accepts(layer, word):
    for (i, j), mask in layer:
        index = 2 * ((word >> i) & 1) + ((word >> j) & 1)
        if not (mask >> index) & 1:
            return False
    return True


def prefix_witness(clauses, omitted):
    sites = 12 * len(clauses)
    if omitted == 2:
        # Alternating truth quartets, zero on all other sites.
        return sum(5 << base for base in range(0, sites, 4))
    # Start from an all-unselected word. In each pad, zero the retained
    # equality pair containing port 3, whose adjoining choice port is one.
    word = encode(clauses, 0, [None] * len(clauses))
    cleared = 9 if omitted == 0 else 12
    for base in range(2 * sites, 3 * sites, 4):
        word &= ~(cleared << base)
    return word


def check_geometry(clauses):
    k = 36 * len(clauses)
    layers = matchings(clauses)
    for layer in layers:
        assert sorted(i for pair, _ in layer for i in pair) == list(range(k))
    assert all(mask == 14 for _, mask in layers[2])
    minimum_or = sum(1 << i for (i, _), _mask in layers[2])
    assert minimum_or.bit_count() == k // 2 and accepts(layers[2], minimum_or)
    for omitted in range(3):
        word = prefix_witness(clauses, omitted)
        assert [accepts(layer, word) for layer in layers] == [i != omitted for i in range(3)]
        assert word.bit_count() == (6 if omitted == 2 else 24) * len(clauses)
    return layers


def support_controls():
    checked = admitted = 0
    fixtures = [[(1, -1, 2)], [(1, 1, 1)], [(-1, 2, 3)],
                [(1, -2, 1), (2, -1, 3)], [(1, 2, 3), (-1, -2, -3)]]
    for clauses in fixtures:
        layers = check_geometry(clauses)
        t = len(clauses)
        expected = set()
        for assignment in range(1 << max(abs(v) for row in clauses for v in row)):
            options = [[None] + [i for i, v in enumerate(row) if truth(v, assignment)]
                       for row in clauses]
            for selected in product(*options):
                word = encode(clauses, assignment, selected)
                assert word.bit_count() == 26*t + 4*selected.count(None)
                assert all(accepts(layer, word) for layer in layers)
                expected.add(word)
        # Enumerate the quotient of just the two fixed matchings, including
        # all zero and one padding orientations. Apply every printed OR.
        local_words = [0]
        for group in range(9*t):
            patterns = (5, 10) if group < 3*t else (0, 15)
            local_words = [old | (p << (4*group)) for old in local_words for p in patterns]
        actual = {word for word in local_words if accepts(layers[2], word)}
        assert actual == expected
        checked += len(local_words)
        admitted += len(actual)
    return checked, admitted


def switch_masses(clauses, q):
    """Homogeneous integer switch masses, omitting their common scale."""
    size = max(abs(v) for row in clauses for v in row)
    skip, pick = q.numerator**4, q.denominator**4
    masses = []
    for switch in (0, 1):
        total = 0
        for assignment in range(1 << size):
            mass = (skip + 3 * switch * pick)**(len(clauses)//32)
            for a, b, c in clauses:
                u, v, w = (truth(literal, assignment) for literal in (a, b, c))
                mass *= sum((skip + (1-switch+u+h)*pick) * (skip + (1-h+v+w)*pick)
                            for h in (0, 1))
            total += mass
        masses.append(total)
    return masses


def local_mass_controls():
    checks = 0
    for signed in product((-1, 1), repeat=3):
        row = tuple((i+1)*sign for i, sign in enumerate(signed))
        clauses = guarded([row], 3, 0)
        for assignment in range(8):
            for switch in range(2):
                for q in (Fraction(1, 3), Fraction(1, 8)):
                    u, v, w = (truth(literal, assignment) for literal in row)
                    calculated = sum((q**4 + 1-switch+u+h) * (q**4 + 1-h+v+w) for h in (0, 1))
                    direct = 0
                    for h in (0, 1):
                        x = assignment | (switch << 3) | (h << 4)
                        options = [[None] + [i for i, l in enumerate(c) if truth(l, x)] for c in clauses]
                        for selected in product(*options):
                            direct += q ** (encode(clauses, x, selected).bit_count() - 52)
                    assert direct == calculated
                    checks += 1
    return checks


def guarded_controls():
    rng = Random(7881)
    row_counts = ((0, 2, 4, 4, 5, 5, 6, 6), (2, 4, 4, 4, 4, 4, 5, 5))
    fixed = None
    reports = []
    output_roles = 0
    for counts in row_counts:
        rows = [corner_clause(corner, i) for corner, count in enumerate(counts) for i in range(count)]
        losses = [loss(rows, x) for x in range(8)]
        assert losses == list(counts)
        m = len(rows)
        names, original, clauses = guarded_instance(rows)
        assert names == [1, 2, 3] and original == rows
        t, k = len(clauses), 36*len(clauses)
        layers = check_geometry(clauses)
        neighbors = [set() for _ in range(k)]
        for layer in layers:
            for (a, b), _ in layer:
                neighbors[a].add(b)
                neighbors[b].add(a)
        assert all(len(adjacent) == 3 for adjacent in neighbors)
        reached = {0}
        stack = [0]
        while stack:
            fresh = neighbors[stack.pop()] - reached
            reached.update(fresh)
            stack.extend(fresh)
        assert len(reached) == k
        if fixed is None:
            fixed = layers[:2]
        assert layers[:2] == fixed
        for switch in range(2):
            assignment = losses.index(min(losses)) | switch << 3
            for j, (a, b, c) in enumerate(rows):
                if switch and not truth(a, assignment) and (truth(b, assignment) or truth(c, assignment)):
                    assignment |= 1 << (4+j)
            selected = [next((i for i, v in enumerate(row) if truth(v, assignment)), None) for row in clauses]
            word = encode(clauses, assignment, selected)
            assert word & 1 == 1-switch
            assert word.bit_count() == 26*t + 4*(min(losses) if switch else m//32)
            assert all(accepts(layer, word) for layer in layers)
            raw = physical_extension(word, k, rng)
            recovered = 0
            for copy in range(24):
                recovered ^= (raw >> (k*copy)) & ((1 << k) - 1)
            assert recovered == word
            output_roles += 24*k
        assert Fraction(k, 200) + 4*m+1+2*t-356*(m//32) == 1-Fraction(863*m, 320)
        assert 1-Fraction(863*m, 320) < -Fraction(k, 30)
        assert Fraction(k, 200) + 5*t - 178*t < -172*t
        p0, p1 = switch_masses(rows, Fraction(1, 1 << 89))
        right, wrong = (p1, p0) if min(losses) == 0 else (p0, p1)
        exponent = (right // wrong).bit_length()-1
        assert right >= 2**exponent * wrong and wrong > 0 and exponent > k//30
        reports.append((min(losses), k, exponent))
    return reports, output_roles


def two_round_controls():
    # Enumerate over one matching's pairs and test the other matching.
    rows = [(-1, 2, -3)]
    layers = matchings(rows)
    joint = {encode(rows, x, [selected]) for x in range(8)
             for selected in [None] + [i for i, v in enumerate(rows[0]) if truth(v, x)]}
    repairable = joint | {word ^ (1 << site) for word in joint for site in range(36)}
    probability = Fraction(1, 2)
    totals, repairs = [], []
    for i, j in combinations(range(3), 2):
        counts = Counter()
        weights, successful = Counter(), Counter()
        alternatives = []
        for (a, b), mask in layers[i]:
            alternatives.append([((x << a) | (y << b)) for x, y in product(range(2), repeat=2)
                                 if (mask >> (2*x+y)) & 1])
        for pieces in product(*alternatives):
            word = sum(pieces)
            if accepts(layers[j], word):
                counts[word & 1] += 1
                weights[word.bit_count()] += 1
                if word in repairable:
                    successful[word.bit_count()] += 1
        for bit in range(2):
            assert score(36, (layers[i], layers[j]), [(1, probability)], {0: bit}) == Fraction(counts[bit], 2**36)
        totals.append(sum(counts.values()))
        # At q=2^-89 this bounds every one-site repair, using the exact
        # total mass of the prefix and the physical distortion <2 for t=1.
        total = sum(n << (89*(36-w)) for w, n in weights.items())
        hits = sum(n << (89*(36-w)) for w, n in successful.items())
        assert 0 < 32*hits < total
        repairs.append(sum(successful.values()))
    assert 3**18 < 2**29
    assert Fraction(36, 200) + 18 - Fraction(89, 4) < -4
    assert Fraction(36, 200) + 29 - Fraction(89, 2) < -15
    return totals, repairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print-guarded", action="store_true",
                        help="read signed triples as JSON from stdin and emit all three matchings")
    if parser.parse_args().print_guarded:
        names, original, clauses = guarded_instance(json.load(sys.stdin))
        json.dump({"old_variables": names, "old_clause_count": len(original),
                   "edge_count": 36*len(clauses), "first_edge": 0,
                   "layers": matchings(clauses)}, sys.stdout)
        print()
        return
    names, original, clauses = guarded_instance([[100, -8, 7000]])
    assert names == [8, 100, 7000] and original == [(2, -1, 3)] * 32 and len(clauses) == 65
    print("Fixed-round words and accepted encodings:", support_controls())
    print("Exact local helper sums:", local_mass_controls())
    print("Guarded (old optimum, edges, floor log2 correct odds), output roles:", guarded_controls())
    print("Two-round support and one-edit repair counts:", two_round_controls())


if __name__ == "__main__":
    main()
