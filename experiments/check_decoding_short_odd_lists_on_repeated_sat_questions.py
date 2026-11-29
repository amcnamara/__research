"""Exercise the exact decoder on signed rows, conditional supports, and hidden verifiers."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from decoding_old_witnesses_from_short_odd_outer_lists import (
    ListPromiseError, decode_old_word, differing_projection, failing_clause, minimal_nonsingleton,
    odd_list_from_worlds, parity_set, restrict_bits, three_worlds_from_signed_triples,
)
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, folded_right_bit, project


def cube_marginals():
    counts = []
    for d in range(1, 5):
        full = range(1 << d)
        first = 0
        for width in range(3, 1 << d, 2):
            for support in combinations(full, width):
                positions, marginal = minimal_nonsingleton(support, d)
                assert len(marginal) == (1 << len(positions)) - 1
                first += len(positions) == d
        counts.append(first)
    assert counts == [0, 4, 8, 16]
    return counts


def explicit_projection_comparison():
    rng = Random(201116)
    tests = hits = 0
    for d in range(1, 6):
        for size in (1, 3, 5, 7):
            for _ in range(20):
                labels = rng.sample(range(1 << (3*d)), size)
                defaults = [rng.randrange(8) for j in range(d)]
                default = sum(v << (3*j) for j, v in enumerate(defaults))
                answer = differing_projection(labels, defaults)
                choices = []
                for coords in product(range(3), repeat=d):
                    support = parity_set(project(v, coords) for v in labels)
                    if support - {project(default, coords)}:
                        choices.append(coords)
                assert (answer is None and not choices) or answer in choices
                hits += answer is not None
                tests += 3**d
    return tests, hits


def ring(n, rng, offset=0):
    assert n % 3 == 0
    clauses = []
    for i in range(n):
        row = tuple(1 + (i+j) % n for j in range(3))
        clauses.append(row)
        if i % 3 != 2:
            clauses.append(tuple(-v for v in row))
    clauses, _ = transformed(clauses, rng)
    return [tuple((abs(v) + offset) * (1 if v > 0 else -1) for v in row) for row in clauses]


def valid_worlds_and_variations():
    rng = Random(338105)
    results = []
    for sizes, copies, vary in (((9,), 3, False), ((12, 21), 7, True), ((30,), 63, False)):
        clauses = []
        for side in sizes:
            offset = sum(len(c) for c in clauses)
            clauses.extend(ring(side, rng, offset))
        gauge, worlds = three_worlds_from_signed_triples(clauses)
        assert set(Counter(abs(lit) for row in clauses for lit in row).values()) == {5}
        assert literal_score(clauses, gauge) * 5 >= 2 * len(clauses)
        assert all(literal_score(clauses, w) == 0 for w in worlds)
        permuted = [rng.sample(range(3), 3) for _ in range(copies)]
        bank = [tuple(worlds[p[h]] for p in permuted) for h in range(3)]
        calls = 0
        cap = 7 if vary else 3

        def query(rows):
            nonlocal calls
            calls += 1
            support = set(odd_list_from_worlds(clauses, bank, rows))
            if vary and calls % 3:
                pivot = rng.randrange(copies)
                literal_position = rng.randrange(3)
                ray = 1 << literal_position
                satisfied = int(clauses[rows[pivot]][literal_position] > 0)
                prefix = min(support) & ~(7 << (3*pivot))
                # A true face has four corners and vanishing projection on either bit.
                face = {prefix | (w << (3*pivot)) for w in range(8)
                        if bool(w & ray) == satisfied}
                support ^= face
            reply = list(support)
            rng.shuffle(reply)
            return reply

        trace = []
        answer = decode_old_word(clauses, copies, cap, query, trace)
        assert literal_score(clauses, answer) == 0 and len(trace) >= len(sizes)
        assert calls <= (len(clauses) + len(sizes)) * ((cap+1)//2)
        checked = []
        for decorated in (False, True):
            _, _, blocks = print_native(clauses, decorated)
            full = lift_named_word(clauses, answer, decorated)
            received, rename = transformed([r for block in blocks for r in block], rng)
            named = {abs(v):full[u] ^ (v < 0) for u, v in rename.items()}
            assert literal_score(received, named) == 0
            checked.append(len(received))
        results.append((sizes, copies, cap, calls, trace, checked))
    inconsistent = [(1, 2, 3), (-1, 2, 3)]
    disconnected_pairs = [(1, 2, 3), (3, 4, 5)]
    assert three_worlds_from_signed_triples(inconsistent) is None
    assert three_worlds_from_signed_triples(disconnected_pairs) is None
    return results


def nontrivial_fibers():
    rng = Random(5411)
    row = [(1, 2, 3)]
    cases = []
    # Fano points give singleton one- and two-site marginals for EVERY selection.
    u = 7
    labels = [sum(h << (3*j) for j in range(u)) for h in range(1, 8)]
    trace = []
    answer = decode_old_word(row, u, 7, lambda _: labels, trace)
    assert trace == [(7, 3, 7, 1)] and literal_score(row, answer) == 0
    cases.append(trace)
    for trial in range(4000):
        patterns = []
        for j in range(5):
            repeated = rng.choice((1, 2, 3))
            patterns.append(rng.sample([1, 2, 3, repeated, repeated], 5))
        labels = sorted(parity_set(sum(p[h] << (3*j) for j, p in enumerate(patterns))
                                   for h in range(5)))
        trace = []
        result = decode_old_word(row, 5, 5, lambda _: labels, trace)
        assert literal_score(row, result) == 0
        if len(trace) == 2:
            cases.append(trace)
            break
    assert len(cases) == 2
    return cases, trial + 1


def explicit_questions():
    # Project every possible question pair onto its common left names.
    clauses = [(1, -2, 3), (-1, 2, -3), (-2, 3, -4), (2, -3, 4)]
    _, words = three_worlds_from_signed_triples(clauses)
    copies = 3
    bank = [(words[k], words[(k+1) % 3], words[(k+2) % 3]) for k in range(3)]
    marginals = {}
    edges = 0
    for outer in product(range(len(clauses)), repeat=copies):
        labels = odd_list_from_worlds(clauses, bank, outer)
        for coords in product(range(3), repeat=copies):
            question = tuple(abs(clauses[row][i]) for row, i in zip(outer, coords))
            support = parity_set(project(v, coords) for v in labels)
            assert marginals.setdefault(question, support) == support
            edges += 1
    unsat = contradictory_source()
    model = SharedRightCharacters(unsat)
    assert min(sum(not any((raw >> (abs(v)-1)) & 1 == (v > 0) for v in row)
                   for row in unsat) for raw in range(512)) == 1
    for row in unsat:
        scope = sorted(map(abs, row))
        labels = model.right_labels([scope])
        assert len(labels) <= 3
        for v in row:
            j = scope.index(abs(v))
            assert parity_set((label >> j) & 1 for label in labels) == {model.word[abs(v)]}
    for malformed in ([], [0], [1, 1, 1], [1 << 10]):
        try:
            decode_old_word([(1, 2, 3)], 3, 3, lambda _: malformed)
        except ListPromiseError:
            pass
        else:
            raise AssertionError("a malformed right list went undetected")
    return edges, len(marginals), sum(len(s) == 3 for s in marginals.values()), len(unsat)


def noisy_print():
    rng = Random(52761)
    clauses = ring(12, rng)
    _, worlds = three_worlds_from_signed_triples(clauses)
    bank = [(w,) * 3 for w in worlds]
    answer = decode_old_word(clauses, 3, 3, lambda rows: odd_list_from_worlds(clauses, bank, rows))
    outer = (0, 2, 5)
    supports = (odd_list_from_worlds(clauses, bank, outer),
                odd_list_from_worlds(clauses, [(answer,) * 3], outer))
    domain = sum(1 << y for y in range(512)
                 if all(any((y >> (3*j+i)) & 1 == (lit > 0)
                            for i, lit in enumerate(clauses[row])) for j, row in enumerate(outer)))
    assert domain.bit_count() == 343 and all(domain >> y & 1 for s in supports for y in s)
    names = {}
    values = [{}, {}]
    records = []
    noise = Fraction(1, 8)
    atom_tables = 0
    for coords in product(range(3), repeat=3):
        fibers = [project(y, coords) for y in range(512)]
        for labels in supports:
            counts = Counter(fibers[y] for y in labels)
            left = parity_set(fibers[y] for y in labels)
            expected = signed = Fraction(1)
            for b, size in counts.items():
                atten = (1 - 2*noise)**size
                expected *= (1 + atten)/2
                signed *= (1 - atten)/2 if b in left else (1 + atten)/2
            full = sum((1 - (1 - 2*noise)**sum((f >> fibers[y]) & 1 for y in labels))
                       for f in range(256) if sum((f >> b) & 1 for b in left) % 2 == 0) / 1024
            assert full == (1 - expected - signed)/8 <= noise*len(labels)/8
            atom_tables += 256

        for f0 in (1, 6, 29, 70):
            star = []
            used = set()
            for sign, f in ((1, f0), (-1, f0 ^ 255)):
                enabled = sum(1 << y for y, b in enumerate(fibers) if (f >> b) & 1) & domain
                while sum(r[0] == sign for r in star) < 15:
                    g = rng.getrandbits(512) & domain
                    h = g ^ (domain ^ enabled) ^ (enabled & rng.getrandbits(512)
                                                    & rng.getrandbits(512) & rng.getrandbits(512))
                    addresses = tuple(min(v, v ^ domain) for v in (g, h))
                    if addresses[0] == addresses[1] or not used.isdisjoint(addresses):
                        continue
                    used.update(addresses)
                    pair = []
                    for v, addr in zip((g, h), addresses):
                        name = names.setdefault(addr, len(names) + 1)
                        for word, labels in zip(values, supports):
                            bit = folded_right_bit(labels, domain, addr)
                            assert word.setdefault(name, bit) == bit
                        pair.append(name if addr == v else -name)
                    star.append((sign, *pair))
            left_bits = tuple(sum((f0 >> fibers[y]) & 1 for y in labels) % 2 for labels in supports)
            records.append((star, left_bits))
    ordinary = []
    for i, (star, left_bits) in enumerate(records):
        for partner in (0, 1):
            p = len(names) + 2*i + partner + 1
            for word, bit in zip(values, left_bits):
                word[p] = bit
            s = (-1)**partner
            ordinary.extend((sign*p, s*a, s*b) for sign, a, b in star)
    costs = tuple(literal_score(ordinary, word) for word in values)
    assert 0 < costs[0] < 3*len(ordinary)/32 and costs[1] == 0
    hidden_sizes = []
    for decorated in (False, True):
        _, _, blocks = print_native(ordinary, decorated)
        received, rename = transformed([r for block in blocks for r in block], rng)
        for word, cost in zip(values, costs):
            full = lift_named_word(ordinary, word, decorated)
            named = {abs(v):full[u] ^ (v < 0) for u, v in rename.items()}
            assert literal_score(received, named) == cost
        hidden_sizes.append(len(received))
    return atom_tables, len(records), len(ordinary), costs, hidden_sizes


if __name__ == "__main__":
    print("First nonsingleton cube marginals by dimension", cube_marginals())
    print("Explicit projections compared with the rank calculation", explicit_projection_comparison())
    print("All contextual incidences, left supports, nonsingletons and one-copy unsatisfiable rows",
          explicit_questions())
    print("Three-coordinate and two-stage conditional traces", nontrivial_fibers())
    print("Hidden mixed-sign rings, query counts, cap reductions and microscopic rows",
          valid_worlds_and_variations())
    print("Exact conditional table entries, sampled stars, raw and hidden verifier scores", noisy_print())
