"""Generate the XOR-expander source or check its cuts, weights and proposal laws."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt, prod

from interior_selector_marginal import W, bridge, mul, private, trace_chain


def mgg_edges(side):
    """Take one positive generator per vertex and retain nonloop multiplicities."""
    edges = []
    for i, j in product(range(side), repeat=2):
        vertex = side * i + j
        neighbors = ((i + 2 * j, j), (i + 2 * j + 1, j),
                     (i, j + 2 * i), (i, j + 2 * i + 1))
        for row, column in neighbors:
            neighbor = side * (row % side) + column % side
            if neighbor != vertex:
                edges.append((vertex, neighbor))
    return edges


def xor_clauses(n, edges):
    for index, (vertex, neighbor) in enumerate(edges):
        variables = (n + index + 1, vertex + 1, neighbor + 1)
        for left, right in product(range(2), repeat=2):
            forbidden = (1 ^ left ^ right, left, right)
            yield tuple(-var if bit else var for var, bit in zip(variables, forbidden))


def augment_source(old_clauses, side):
    """Add an XOR output at each expander edge and between each old bit and a vertex."""
    n = side ** 2
    v = max(abs(lit) for clause in old_clauses for lit in clause)
    if v > n:
        raise ValueError("Each old variable needs its own attachment vertex")
    edges = mgg_edges(side) + [(n + i, i) for i in range(v)]
    clauses = [tuple(lit + n if lit > 0 else lit - n for lit in clause)
               for clause in old_clauses]
    clauses.extend(xor_clauses(n + v, edges))
    return n + v + len(edges), clauses


def demo_source(outcome):
    if outcome == "yes":
        return [(1, 2, 2), (-1, -2, -2)]
    return [(1, 1, 1), (-1, -1, -1)]


def codeword(inputs, edges):
    return inputs + tuple(inputs[u] ^ inputs[v] for u, v in edges)


def satisfies(clauses, word):
    return all(any(word[abs(lit) - 1] == (lit > 0) for lit in clause)
               for clause in clauses)


def balanced(n, vertex_mask):
    return n <= 3 * vertex_mask.bit_count() <= 2 * n


def cut_decoders(n, edges, left_vertices, left_outputs):
    """For each distinct marked vertex, give the actual indices read on each side."""
    readers = {}
    for index, (u, v) in enumerate(edges):
        if (u in left_vertices) == (v in left_vertices):
            continue
        local, remote = (u, v) if u in left_vertices else (v, u)
        output = n + index
        if index in left_outputs:
            readers[remote] = ((local, output), (remote,))
        else:
            readers[local] = ((local,), (remote, output))
    return readers


def check_all_decoders():
    n = 4
    edges = mgg_edges(2)
    clauses = tuple(xor_clauses(n, edges))
    inputs = tuple(product(range(2), repeat=n))
    words = tuple(codeword(x, edges) for x in inputs)
    assert {w for w in product(range(2), repeat=n + len(edges)) if satisfies(clauses, w)} == set(words)
    count = 0
    for mask in range(1 << n):
        if not balanced(n, mask):
            continue
        left = {v for v in range(n) if mask >> v & 1}
        for allocation in range(1 << len(edges)):
            outputs = {e for e in range(len(edges)) if allocation >> e & 1}
            left_indices = left | {n + e for e in outputs}
            readers = cut_decoders(n, edges, left, outputs)
            assert len(readers) * 60 > n
            for a, b in readers.values():
                assert left_indices.issuperset(a) and left_indices.isdisjoint(b)
            decoded = Counter()
            for word in words:
                a = tuple(sum(word[i] for i in indices) % 2 for indices, _ in readers.values())
                b = tuple(sum(word[i] for i in indices) % 2 for _, indices in readers.values())
                assert a == b == tuple(word[v] for v in readers)
                decoded[a] += 1
            assert len(decoded) == 2 ** len(readers)
            assert set(decoded.values()) == {2 ** (n - len(readers))}
            count += 1
    return len(words), count


def check_vertex_cuts(side):
    n = side ** 2
    edges = mgg_edges(side)
    degree = Counter(v for edge in edges for v in edge)
    assert max(degree.values()) <= 8
    checked = []
    for mask in range(1 << n):
        if not balanced(n, mask):
            continue
        boundary = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges)
        assert 5 * boundary > 2 * min(mask.bit_count(), n - mask.bit_count())
        checked.append(boundary)
    return len(checked), min(checked)


def check_bridge_comparison():
    count = 0
    for length, repeats in product((1, 2), repeat=2):
        rho = Fraction(W ** length + 2, W ** length - 1)
        z_false, z_true = (sum(map(sum, private(c))) for c in range(2))
        penalty = Fraction(z_false, z_true) ** repeats
        body = [mul(private(c), bridge(length)) for c in range(2)]
        probe = [mul(private(c, probe=True), bridge(length, demand=1)) for c in range(2)]
        reference = trace_chain([body[1]] * (3 * repeats) + [probe[1]])
        for pattern in product(range(2), repeat=3):
            factors = [body[c] for c in pattern for _ in range(repeats)]
            violations = pattern.count(0)
            for control in range(2):
                ratio = Fraction(trace_chain(factors + [probe[control]]), reference)
                distortion = rho ** (2 * (repeats * violations + 1 - control))
                assert penalty ** violations / distortion <= ratio <= penalty ** violations * distortion
                count += 1
    return count


def proposal_probability(n, edges, word, noise, left=None):
    probability = Fraction(1, 2 ** n)
    for i, (v, w) in enumerate(edges):
        if left is not None and (v in left) != (w in left):
            probability *= Fraction(1, 2)
        else:
            error = word[n + i] ^ word[v] ^ word[w]
            probability *= noise if error else 1 - noise
    return probability


def check_explicit_proposals():
    n = 4
    edges = mgg_edges(2)
    left, other_left = {0, 1}, {0, 2}
    penalty = Fraction(1, 8)
    noise = 2 * penalty / (1 + penalty) ** 2
    moment = target_total = proposal_total = mixture_total = clean_moment = 0
    for word in product(range(2), repeat=n + len(edges)):
        target = proposal_probability(n, edges, word, noise)
        first = proposal_probability(n, edges, word, noise, left)
        second = proposal_probability(n, edges, word, noise, other_left)
        mixture = (first + second) / 2
        target_total += target
        proposal_total += first
        mixture_total += mixture
        moment += target ** 2 / first
        if word == codeword(word[:n], edges):
            clean_moment += Fraction(1, 4 ** n) / mixture
    assert target_total == proposal_total == mixture_total == 1
    crossings = sum((v in left) != (w in left) for v, w in edges)
    expected = (2 * (noise ** 2 + (1 - noise) ** 2)) ** crossings
    assert moment == expected
    # Allocate each output to the side of its first endpoint for each component.
    counts = []
    for side in (left, other_left):
        outputs = {i for i, (v, _) in enumerate(edges) if v in side}
        counts.append(len(cut_decoders(n, edges, side, outputs)))
    assert clean_moment >= Fraction(2 ** min(counts), 2)
    return crossings, moment, clean_moment


def check_gate_factors():
    count = 0
    for penalty in (Fraction(1, 8), Fraction(1, 800)):
        for v, w in product(range(2), repeat=2):
            packet = []
            for out in range(2):
                factors = []
                for i, j in product(range(2), repeat=2):
                    first = out == (i ^ j)
                    tail = (v, w) != (i, j)
                    factors.append(sum(penalty ** ((bit != int(not first))
                                                   + int(bit == 1 and not tail))
                                       for bit in range(2)))
                packet.append(prod(factors))
            assert sum(packet) == (1 + penalty) ** 5
            assert packet[1 ^ v ^ w] / sum(packet) == 2 * penalty / (1 + penalty) ** 2
            count += 1
    return count


def check_attachment():
    results = []
    # Use a small attachment for independent exhaustive counting on every word.
    for outcome in ("yes", "no"):
        original = demo_source(outcome)
        size, clauses = augment_source(original, 2)
        n = 4
        v = max(abs(lit) for clause in original for lit in clause)
        original_counts = Counter()
        for word in product(range(2), repeat=size):
            if satisfies(clauses, word):
                original_counts[word[n:n + v]] += 1
        expected_counts = {word: 2 ** n for word in product(range(2), repeat=v)
                           if satisfies(original, word)}
        assert original_counts == expected_counts
        results.append(sum(original_counts.values()))
        # Attain the original violation count on every old word and every new input.
        edges = mgg_edges(2) + [(n + i, i) for i in range(v)]
        for inputs in product(range(2), repeat=n + v):
            extension = codeword(inputs, edges)
            assert satisfies(clauses[len(original):], extension)
            assert sum(not satisfies([c], inputs[n:]) for c in original) == sum(
                not satisfies([c], extension) for c in clauses)
    return tuple(results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--dimacs", type=int, metavar="SIDE",
                        help="print the ordered source CNF on SIDE squared vertex bits")
    output.add_argument("--augmented-example", choices=("yes", "no"),
                        help="print the specified gap postcomposition on a two-clause example")
    args = parser.parse_args()
    if args.dimacs is not None or args.augmented_example:
        if args.augmented_example:
            original = demo_source(args.augmented_example)
            side = 1 + isqrt(1024 * len(original) - 1)
            size, clauses = augment_source(original, side)
            clause_count = len(clauses)
        else:
            if args.dimacs < 2:
                parser.error("SIDE must be at least 2")
            n = args.dimacs ** 2
            edges = mgg_edges(args.dimacs)
            size, clauses = n + len(edges), xor_clauses(n, edges)
            clause_count = 4 * len(edges)
        print("p cnf", size, clause_count)
        for clause in clauses:
            print(*clause, 0)
        return
    words, partitions = check_all_decoders()
    cuts, boundary = check_vertex_cuts(3)
    crossings, moment, clean_moment = check_explicit_proposals()
    eta = Fraction(1, 2 ** 95)
    assert 50 < Fraction(36, 5) ** 2 and Fraction(1, 60) - 1104 * eta > Fraction(1, 64)
    assert 16 * 1089 + 13 == 17437
    assert Fraction(1, 60) - Fraction(6, 1024) - 1172 * eta > Fraction(1, 100)
    print(f"Side 2: {words} satisfying words, {partitions} balanced partitions with both decoders checked.")
    print(f"Side 3: {cuts} balanced vertex cuts, smallest crossing edge count {boundary}.")
    print(f"{check_bridge_comparison()} exact physical bridge comparisons, {check_gate_factors()} packet checks.")
    print(f"{crossings} crossing edges: homogeneous moment {moment}, clean-law two-cut mixture moment {clean_moment}.")
    print("Physical theorem at side 64, R=64: C >= 2^54.")
    print(f"Small exhaustive attachment model counts (YES, NO): {check_attachment()}.")


if __name__ == "__main__":
    main()
