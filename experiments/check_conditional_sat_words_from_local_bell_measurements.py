"""Compare the recovered words with full phase sums, physical amplitudes and native rows."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
from random import Random

import numpy as np

from check_sat_loss_at_five_row_junctions import print_native
from conditional_sat_words_from_local_bell_measurements import BellWalkVerifier, row_walk
from full_support_on_regular_column_directions import echelon
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def independent_edges(s):
    n = isqrt(s - 1) + 1
    edges = []
    for x, y in product(range(n), repeat=2):
        moves = [(x, y)] * 8
        for sign in (1, -1):
            for shift in (0, 1):
                moves.extend(((x + sign*(2*y + shift), y), (x, y + sign*(2*x + shift))))
        edges.append([(a % n)*n + b % n for a, b in moves])
    return edges


def walk_score(edges, good, k):
    layer = [int(good[v % len(good)]) for v in range(len(edges))]
    for _ in range(1, k):
        layer = [sum(layer[w] for w in edges[v]) if good[v % len(good)] else 0
                 for v in range(len(edges))]
    return F(sum(layer), len(edges)*16**(k-1))


def walk_checks():
    count = 0
    for s in range(1, 10):
        edges = independent_edges(s)
        assert list(map(Counter, edges)) == list(map(Counter, row_walk(s)))
        for mask in range(1 << s):
            good = [(mask >> i) & 1 for i in range(s)]
            bad = F(sum(1 - good[i % s] for i in range(len(edges))), len(edges))
            for k in range(1, 7):
                assert walk_score(edges, good, k) <= (1 - bad)*(1 - bad/20)**(k-1)
                count += 1
    return count


def row_truths(clauses, word):
    return [any(word[abs(x)-1] ^ (x < 0) for x in clause) for clause in clauses]


def direct_scores(clauses, blocks, k):
    edges = independent_edges(len(clauses))
    return {out: walk_score(edges, row_truths(clauses, [b ^ block[2] for b, block in zip(out, blocks)]), k)
            for out in product(range(2), repeat=len(blocks))}


def brute_prefix(blocks, scores, prefix, outcomes):
    rank = len(blocks[0][0])
    total = F(0)
    for tail in product(range(3), repeat=rank-len(prefix)):
        u = prefix + tail
        probabilities = [F(3, 8) if sum(a*b for a, b in zip(u, v)) % 3 != g else F(0)
                         for v, g, _ in blocks]
        for out, score in scores.items():
            if out[:len(outcomes)] == outcomes:
                total += score * prod(p if a else 1-p
                                      for a, p in zip(out[len(outcomes):], probabilities[len(outcomes):]))
    return total / 3**(rank-len(prefix))


def native_check(clauses, word):
    raw = sum(v << i for i, v in enumerate(word))
    failures = row_truths(clauses, word).count(False)
    rows = 0
    for decorated, anchor in product((False, True), range(2)):
        _, size, printed = print_native(clauses, decorated)
        full = lift_word(clauses, raw, decorated, anchor, False)
        assert full.bit_length() <= size
        packed = full.to_bytes((size+7)//8, "little")
        def literal(lit):
            byte, bit = divmod(abs(lit)-1, 8)
            return ((packed[byte] >> bit) & 1) ^ (lit < 0)
        assert sum(not any(map(literal, row)) for block in printed for row in block) == failures
        rows += sum(map(len, printed))
    return rows


def prefix_checks(rng):
    counts = Counter()
    for rank, k in ((2, 1), (3, 2), (2, 3)):
        blocks = [(tuple(rng.randrange(3) for _ in range(rank)), rng.randrange(3), rng.randrange(2))
                  for _ in range(4)]
        clauses = [tuple(i*rng.choice((-1, 1)) for i in rng.sample(range(1, 5), 3)) for _ in range(6)]
        verifier = BellWalkVerifier(clauses, blocks, k)
        scores = direct_scores(clauses, blocks, k)
        for length in range(rank + 1):
            for u in product(range(3), repeat=length):
                for end in (range(5) if length == rank else (0,)):
                    for prefix in product(range(2), repeat=end):
                        assert verifier.value(u, prefix) == brute_prefix(blocks, scores, u, prefix)
                        counts["prefixes"] += 1
        word, u, outcomes, trace = verifier.recover()
        assert trace[-1] == scores[outcomes] and all(a <= b for a, b in zip(trace, trace[1:]))
        counts["strict_phase_steps"] += sum(a < b for a, b in zip(trace[:rank], trace[1:rank+1]))
        counts["strict_label_steps"] += sum(a < b for a, b in zip(trace[rank:], trace[rank+1:]))
        counts["native_rows"] += native_check(clauses, word)
    assert min(counts["strict_phase_steps"], counts["strict_label_steps"]) > 0
    return counts


def all_except(sites, target):
    return [tuple((i+1)*(-1 if a else 1) for i, a in zip(sites, bits))
            for bits in product(range(2), repeat=3) if bits != tuple(target[i] for i in sites)]


def large_rank(rng):
    results = []
    for rank in (24, 64):
        # The long repeated basis protects every nonzero row word, also after a dense row change.
        basis = [tuple(0 if j < i else 1 if i == j else rng.randrange(3) for j in range(rank))
                 for i in range(rank)]
        assert len(echelon(basis, rank, 3)[1]) == rank
        directions = [(1, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2)]
        gauges = tuple(rng.randrange(2) for _ in directions)
        target = tuple(g ^ int(rank == 64 and i == 4) for i, g in enumerate(gauges))
        centers = (1, 2)
        blocks = [(tuple((a*x+b*y) % 3 for x, y in zip(*basis[:2])),
                   (a*centers[0]+b*centers[1] + (g ^ bit)) % 3, g)
                  for (a, b), g, bit in zip(directions, gauges, target)]
        clauses = sum((all_except(sites, target) for sites in ((0, 1, 2), (2, 3, 4), (1, 4, 5))), [])
        rng.shuffle(clauses)
        length = 8*rank
        # s2 <= rank + len(directions) by counting projective classes.
        H = F(3**rank - 1, 2**length)
        Q = 2 * 3**(2*rank+len(directions)) * H
        assert Q < 1 and 2**(2*len(blocks))*H < F(1, 10000)
        assert Q / 3**rank < F(1, 10000)
        phase_mass = F(1, 9) if rank == 24 else F(1, 24)
        assert (1-2**(2*len(blocks))*H)*phase_mass/(1+H) > F(1, 25)
        # The public algorithm first tries a one-row walk and stops on literal verification.
        word, _, _, trace = BellWalkVerifier(clauses, blocks, 1).recover()
        assert trace[-1] == 1 and all(row_truths(clauses, word))
        # Keep the very same feasible matrix and reader on a genuine gap NO.
        no = all_except((0, 1, 2), gauges) + [tuple((i+1)*(-1 if gauges[i] else 1) for i in range(3))]
        no_word, _, _, _ = BellWalkVerifier(no, blocks, 2).recover()
        assert row_truths(no, no_word).count(False) == 1 > F(3*len(no), 32)
        results.append((rank, rank*length+2*len(blocks), native_check(clauses, word), native_check(no, no_word)))
    return results


def rare_perfect_words():
    checked = []
    for rank in (8, 16, 32, 64):
        g = 3*((rank.bit_length()-1)//3)
        blocks = [(tuple(int(j == i) for j in range(rank)), 0, 0) for i in range(g)]
        target = (1,)*g
        rows = [row for i in range(0, g, 3) for row in all_except((i, i+1, i+2), target)]
        copies = len(rows)*(isqrt((rank-1)//len(rows))+1)**2
        clauses = rows * copies
        # Independent dual phases on disjoint data directions. A wrong-Bell label costs 1/4.
        perfect = F(1, 4**g)
        assert perfect >= F(1, rank**2) and (1-F(1, 4)**3)/7 == F(9, 64) > F(3, 32)
        hbound = F(3**rank-1, 2**(8*rank))
        qbound = 2 * 3**(2*rank)*hbound
        ideal_low = (1-2**(2*g)*hbound)*perfect/(1+hbound)
        ideal_high = (1+2**(2*g)*hbound)*perfect/(1-hbound)
        assert ideal_low >= F(99, 100)*perfect and ideal_high <= F(101, 100)*perfect
        assert qbound/3**rank < perfect/10000
        verifier = BellWalkVerifier(clauses, blocks, 1)
        word, _, _, trace = verifier.recover()
        assert trace[0] == 1-F(9, 64) and trace[-1] == 1 and word == target
        checked.append((rank, g, perfect.denominator, native_check(clauses, word)))
    return checked


def density_checks():
    # Contract all 2-site POVM outcomes on actual pure fibers. Compare to the small-rank phase-pair algorithm.
    roots = np.exp(2j*np.pi*np.arange(3)/3)
    v = ((1, 0), (0, 1), (1, 1))
    g = (1, 0, 2)
    blocks = list(zip(v, g, (0, 1, 0)))
    clauses = all_except((0, 1, 2), (0, 1, 0))
    scores = direct_scores(clauses, blocks, 2)
    forms = np.array(list(product(range(3), repeat=2)))
    words = np.array(list(product((1, 2), repeat=6)))
    syndromes = words @ np.repeat(np.array(v), 2, axis=0) % 3
    effects, pair_elements = [], []
    for direction, basis in zip(v, g):
        bell = np.array([1, 0, 0, -roots[2*basis % 3]]) / np.sqrt(2)
        effect = np.outer(bell, bell.conj())
        block_effect = [np.eye(4)-effect, effect]
        effects.append(block_effect)
        phases = np.array([roots[(sum(a*b for a, b in zip(u, direction))*np.array([2, 3, 3, 4])) % 3]/2
                           for u in forms])
        matrices = [phases.conj() @ e @ phases.T for e in block_effect]
        pair_elements.append(matrices)
        assert all(abs(p-(0 if sum(a*b for a, b in zip(u, direction)) % 3 == basis else 3/8)) < 1e-12
                   for u, p in zip(forms, np.diag(matrices[1])))
        assert abs(np.trace(effect)/4-0.25) < 1e-12
    count, prefixes, strict = 0, 0, 0
    for target in forms:
        fiber = np.all(syndromes == target, axis=1).astype(float)
        lam = 9 * sum(fiber)/len(words)
        fiber /= np.linalg.norm(fiber)
        coefficients = roots[-(forms @ target) % 3] / 3
        direct, paired = {}, {}
        for out in scores:
            effect = np.kron(effects[0][out[0]], np.kron(effects[1][out[1]], effects[2][out[2]]))
            direct[out] = float(np.vdot(fiber, effect @ fiber).real)
            gram = prod(e[a] for e, a in zip(pair_elements, out))
            paired[out] = float((np.vdot(coefficients, gram @ coefficients) / lam).real)
            assert abs(direct[out]-paired[out]) < 1e-12
            count += 1
        assert abs(sum(direct.values())-1) < 1e-12
        goal = sum(p*float(scores[o]) for o, p in direct.items())/2
        prefix = ()
        def surplus(outcomes, table):
            return sum(p*(float(scores[o])-goal) for o, p in table.items() if o[:len(outcomes)] == outcomes)
        for _ in blocks:
            for a in range(2):
                assert abs(surplus(prefix+(a,), paired)-surplus(prefix+(a,), direct)) < 1e-12
                prefixes += 1
            candidates = [(surplus(prefix+(a,), paired), a) for a in range(2)]
            chosen, a = max(candidates)
            assert chosen >= surplus(prefix, paired)/2-1e-12 and chosen > 0
            strict += chosen > surplus(prefix, paired)/2+1e-10
            prefix += (a,)
        assert scores[prefix] > goal
    return count, prefixes, strict


if __name__ == "__main__":
    rng = Random(836275)
    print("Exact padded-walk survival bounds:", walk_checks())
    print("All phase and label prefixes, complete native words:", dict(prefix_checks(rng)))
    print("Two-rank Born probabilities and coherent surplus children:", density_checks())
    print("Rank, number of ternary qudits, passing and NO native rows:", large_rank(rng))
    print("Inverse-power perfect words (rank, blocks, inverse mass, native rows):", rare_perfect_words())
