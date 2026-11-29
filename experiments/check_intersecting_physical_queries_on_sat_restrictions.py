"""Finite certificates and noisy local relations on literal signed SAT restrictions."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_coded_inputs_for_the_physical_gap import proper_loss
from intersecting_physical_queries_on_sat_restrictions import (
    PhysicalCycleEncoder, decide_from_edges, decide_from_tapes, pair_relation,
    plausible_pairs, printed_restriction, relation_costs, verified_word,
)


def local_or_rules():
    relations = [frozenset(c) for k in (1, 2) for c in combinations(range(4), k)]
    cases = 0
    for left, right in product((0, 1), repeat=2):
        parent = left | right
        for lrel, rrel in product(relations, repeat=2):
            if 2 * parent + left not in lrel or 2 * parent + right not in rrel:
                continue
            assert decide_from_edges(1, lambda leaf: (left, right)[leaf[0]],
                                     lambda prefix, child: (lrel, rrel)[child]) == parent
            cases += 1
    return cases


def compositions(total, count):
    if count == 1:
        yield (total,)
        return
    for v in range(total + 1):
        for tail in compositions(total - v, count - 1):
            yield (v,) + tail


def threshold_check():
    pairs = list(combinations(range(4), 2))
    one = [relation_costs({pair: 1}, target) for target in range(4) for pair in pairs]
    tests = []
    for size in (5, 10, 15):
        best = 2 * size
        compared = 0
        for masses in compositions(size, len(pairs)):
            costs = []
            for target in range(4):
                forced = [sum(n * item[i] for n, item in zip(masses, one[6*target:6*target+6]))
                          for i in range(3)]
                costs.append(max(2 * forced[0], 2 * forced[1], forced[2]))
            best = min(best, sorted(costs)[2])
            compared += 1
        assert F(best, 2 * size) == F(1, 5)
        tests.append(compared)
    witness = [(0, 1), (0, 2), (1, 2), (1, 2), (0, 3)]
    selections = [(0, 0, 1, 2, 0), (1, 0, 1, 1, 3), (0, 2, 2, 2, 3)]
    for target, generated in enumerate(selections):
        assert all(v in pair for v, pair in zip(generated, witness))
        diffs = [v ^ target for v in generated]
        assert sum(d >> 1 for d in diffs) == sum(d & 1 for d in diffs) == 1
    repeated = {frozenset((0, 3)): 10, frozenset((1, 2)): 6}
    assert plausible_pairs(repeated, F(3, 16)) == {0, 3}
    assert F(10, 16) < F(2, 3)
    return tests, len(selections)


def padding_checks():
    tests = 0
    for clauses in (((1, 2, 3), (-1, -2, -3)),
                    tuple(tuple(s * i for s, i in zip(pattern, (1, 2, 3)))
                          for pattern in product((-1, 1), repeat=3))):
        for depth in range(4):
            for prefix in product((0, 1), repeat=depth):
                posted = printed_restriction(clauses, 3, prefix)
                assert len(posted) == len(clauses) + 12
                assert all(len({abs(v) for v in row}) == 3 for row in posted)
                for word in product((0, 1), repeat=3):
                    expected = word[:depth] == prefix and all(
                        any(word[abs(v)-1] == (v > 0) for v in row) for row in clauses)
                    yes = False
                    for helpers in product((0, 1), repeat=2):
                        assignment = word + helpers
                        holds = all(any(assignment[abs(v)-1] == (v > 0) for v in row)
                                    for row in posted)
                        yes |= holds
                        tests += 1
                    assert yes == expected
    return tests


def physical_restrictions():
    decisions = successes = edge_checks = marker_reads = refuted = 0
    rng = Random(719413)
    for decorated in (False, True):
        for bank in (0, 5):
            for signs in range(16):
                code = PhysicalCycleEncoder(signs, 4, 2, decorated, excluded_bank=bank)
                masks = {}
                truth = {bits: int(code.leaf(bits))
                         for bits in product((0, 1), repeat=code.variables)}
                for depth in reversed(range(code.variables)):
                    for bits in product((0, 1), repeat=depth):
                        truth[bits] = truth[bits + (0,)] | truth[bits + (1,)]
                for packet in product((0, 1), repeat=2):
                    masks[packet] = int(min(proper_loss(code.printing.printer.source(packet), z)
                                            for z in range(32)) == 0)

                def exact(prefix):
                    return decide_from_tapes(code.variables, code.leaf, code.emit, code.match, prefix)

                def noisy(prefix, bit):
                    child = prefix + (bit,)
                    r, s = code.match(prefix, child)
                    w, d = code.emit(prefix, r)
                    v, e = code.emit(child, s)
                    assert w == v
                    counts = Counter()
                    for extra in range(16):
                        flip = (extra in (0, 1, 2), extra in (3, 4, 5))
                        a = tuple(z ^ flip[len(prefix) % 2] for z in d)
                        b = tuple(z ^ flip[len(child) % 2] for z in e)
                        counts[pair_relation(a, b)] += 1
                    return plausible_pairs(counts, F(3, 16))

                for prefix, value in truth.items():
                    assert exact(prefix) == value
                    assert decide_from_edges(code.variables, code.leaf, noisy, prefix) == value
                    decisions += 2
                    if len(prefix) == code.variables:
                        continue
                    for child in (prefix + (0,), prefix + (1,)):
                        tapes = list(product(range(2), range(2), range(len(code.tags(prefix))), range(4)))
                        rng.shuffle(tapes)
                        right = set()
                        matches = 0
                        for r in tapes:
                            a, b = code.couple(prefix, child, r)
                            q, d = code.emit(prefix, a)
                            q2, e = code.emit(child, b)
                            right.add(b)
                            assert d[masks[q[:2]]] == value
                            assert e[masks[q2[:2]]] == truth[child]
                            matches += q == q2
                            edge_checks += 1
                        assert len(right) == len(tapes)
                        common = set(code.tags(prefix)).intersection(code.tags(child))
                        assert F(matches, len(tapes)) == F(len(common), len(code.tags(prefix)))
                for finder in (exact, lambda p: decide_from_edges(code.variables, code.leaf, noisy, p)):
                    w = verified_word(code.variables, code.leaf, finder)
                    assert (w is not None) == bool(truth[()])
                    if w is not None:
                        assert code.leaf(w)
                        successes += 1
                # Check every marker in one complete matched query by reading literal signs.
                r, s = code.match((), (0,))
                w, d = code.emit((), r)
                assert w == code.emit((0,), s)[0]
                assert code.printing.seed_from_rows(0, 4, lambda i: code.printing.row(w, i)) == w
                marker_reads += 2 + code.printing.switch_count
                try:
                    bad = (s[0] ^ 1,) + s[1:]
                    decide_from_tapes(code.variables, code.leaf, code.emit, lambda *_: (r, bad))
                except ValueError:
                    refuted += 1
                else:
                    raise AssertionError("accepted two different printed queries")
                assert not set.intersection(*(set(code.tags((0,) * i)) for i in range(code.variables + 1)))
                if bank == 0:
                    assert set(code.tags(())).isdisjoint(code.tags((0, 0)))
    return decisions, successes, edge_checks, marker_reads, refuted


def large_print():
    out = []
    for decorated in (False, True):
        code = PhysicalCycleEncoder(6, 16, 80, decorated, excluded_bank=17)
        root_tags = set(code.tags(()))
        for depth in range(1, 17):
            assert len(root_tags.intersection(code.tags((0,) * depth))) == 15
        assert not set.intersection(*(set(code.tags((0,) * i)) for i in range(17)))
        word = verified_word(code.variables, code.leaf, lambda p: decide_from_tapes(
            code.variables, code.leaf, code.emit, code.match, p))
        assert word is not None and code.leaf(word)
        q, _ = code.emit((), (1, 0, 13, (1 << 80) - 1))
        assert code.printing.seed_from_rows(0, 16, lambda i: code.printing.row(q, i)) == q
        out.append((code.printing.rows, word, F(15, 4 * 16**2 * (1 << 80))))
    error = F(1, 64)
    biased = error**2 / (error**2 + (1 - error)**2 / (1 << 20))
    assert biased > F(99, 100)
    return out, biased


if __name__ == "__main__":
    print("All parent/child OR relations passing the true pair:", local_or_rules())
    print("Complete relation distributions and endpoint-error witnesses:", threshold_check())
    print("Literal proper padding assignments:", padding_checks())
    print("Exact/noisy prefix decisions, returned passing words, coupled tape pairs, marker reads and rejected certificates:",
          physical_restrictions())
    print("Large-bank physical words, independent collision probabilities and biased conditional error:",
          large_print())
