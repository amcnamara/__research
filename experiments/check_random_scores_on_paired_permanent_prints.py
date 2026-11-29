"""Compare homogeneous local correction and the fixed paired host with independent exact scores."""

from collections import Counter
from itertools import permutations, product
from math import factorial
from random import Random
import sys

import networkx as nx

from average_and_pointwise_projective_support import registered_moduli, registered_prime
from check_input_pivots_for_projective_witness_tensors import literal_test
from check_planar_faces_of_projective_exact_cover import accepts, reference_score
from counting_witnesses_from_prime_field_scores import integer_from_residues, padding_score
from matching_signed_exact_cover_components import matching_core_word, reduced_print
from random_scores_on_paired_permanent_prints import (
    corrected_core_value, curve_point, doubled_host, fixed_panel_core, frozen_extension,
    matrix_target, permanent_from_random_scores, registered_sampler,
)
from signed_exact_cover_component_prints import graph_ports, mixed_print, packet


def uniform_curves():
    histograms = []
    for prime in (3, 5, 7):
        joint = Counter()
        for a, b, c, d in product(range(prime), repeat=4):
            images = []
            for t in (1, 2):
                head, scale = curve_point([(0, 2)], [(a, b)], [(c, d)], t, prime)
                raw = tuple(scale*x % prime for x in head[0]) if scale else (0, 0)
                assert raw == ((t*a+t*t*c) % prime, (2+t*b+t*t*d) % prime)
                images.append(raw)
            joint[tuple(images)] += 1
        assert len(joint) == prime**4 and set(joint.values()) == {1}
        pair_counts = Counter()
        for (u, v), count in joint.items():
            if any(u) and any(v):
                direction = tuple(y*pow(x, -1, prime) % prime if x else prime for x, y in (u, v))
                pair_counts[direction] += count
        assert len(pair_counts) == (prime+1)**2 and set(pair_counts.values()) == {(prime-1)**2}
        histograms.append((prime, len(joint), next(iter(pair_counts.values()))))
    return histograms


def permanent(matrix):
    return sum(all(row[j] for row, j in zip(matrix, perm)) for perm in permutations(range(len(matrix))))


def count_pinned(core, fixed, rows, mapping):
    """Search the literal equations with unit propagation, then check every completed physical word."""
    def recurse(bits):
        while True:
            changes, branch = {}, None
            for row in rows:
                live = [v for v in row if abs(v) not in bits]
                true_count = sum(bits[abs(v)] == (v > 0) for v in row if abs(v) in bits)
                if true_count > 1 or not (true_count or live):
                    return 0
                if true_count or len(live) == 1:
                    for v in live:
                        value = int((v > 0) != bool(true_count))
                        if changes.setdefault(abs(v), value) != value:
                            return 0
                elif len(live) > 1 and (branch is None or len(live) < len(branch)):
                    branch = live
            if not changes:
                break
            bits = {**bits, **changes}
        if branch is None:
            word = {j: bits[v] ^ flip for j, (v, flip) in mapping.items()}
            assert literal_test(core, word)
            return 1
        result = 0
        for chosen in branch:
            fill = {abs(v): int((v == chosen) == (v > 0)) for v in branch}
            result += recurse({**bits, **fill})
        return result
    return recurse(fixed)


def host_controls():
    results = []
    for side in (2, 3, 4):
        vertices, edges, _ = doubled_host(side)
        graph = nx.Graph(edges)
        assert nx.is_connected(graph) and nx.is_bipartite(graph)
        assert len(graph) == vertices and set(dict(graph.degree).values()) == {3}
        assert nx.check_planarity(graph)[0] == (side == 2)
        base, size, reps = fixed_panel_core(side)
        assert size == 63*vertices
        core, n, join = frozen_extension(base, size, 1, 2)
        occurrences = Counter(abs(v) for row in core for v in row)
        assert occurrences[join] == 7 and max(occurrences.values()) == 8
        assert all(len(set(map(abs, row))) == len(row) == 3 for row in core)
        model, mapping = reduced_print(core, range(1, n+1))
        assert all(mapping[j] == (0, 0) for j in range(size+1, n+1))
        assert len(model.rows) == vertices and set(Counter(abs(v) for r in model.rows for v in r).values()) == {2}
        word = matching_core_word(core, range(1, n+1))
        assert literal_test(core, word) and all(j in word for j in range(1, n+1))
        seen = Counter()
        masks = range(1 << (side**2)) if side <= 3 else (0, 0x8421, 0x7711, 0xffff)
        for mask in masks:
            matrix = [[(mask >> (i*side+j)) & 1 for j in range(side)] for i in range(side)]
            target = matrix_target(matrix, n, reps)
            pinned = {0: 0}
            for j, pair in enumerate(target, 1):
                if pair[1] == 0:
                    v, flip = mapping[j]
                    assert pinned.setdefault(v, flip) == flip
            count = count_pinned(core, pinned, model.rows, mapping)
            assert count == permanent(matrix)
            seen[count] += 1
        results.append((side, vertices, size, sorted(seen.items())))
    return results


def direct_path(prime, points):
    """Ordinary adjacent-pair DP on the explicit nonconstant triples, followed by the zero pads."""
    x, y = points[:2]
    states = [a*b % prime for a in x for b in y]
    for pair in points[2:-3]:
        t = [0, 0, 0, 0]
        for ab, entry in enumerate(states):
            for c in range(2):
                if (ab, c) not in ((0, 0), (3, 1)):
                    dest = 2*(ab % 2)+c
                    t[dest] += entry*pair[c]
        states = [s % prime for s in t]
    a, b, c = points[-3:]
    return sum(states)*a[0]*b[0]*c[0] % prime


def complete_print(rng):
    n, core = 3, packet((1, 2, 3), (1,))
    prime = registered_prime(n)
    calls, previous_print = Counter(), []

    def evaluate(p, rows, points):
        if not previous_print:
            assert tuple(rows[:len(core)]) == tuple(core)
            assert len(points) == (n+16)**3 and rows[-1] == (1, -(len(points)-2), n+1)
            assert max(Counter(abs(v) for row in rows for v in row).values()) == 8
            previous_print.append(rows)
        assert rows is previous_print[0] and p == prime
        u, v, w = points[:n]
        assert all(a == 1 or (a, b) == (0, 1) for a, b in (u,v,w))
        score = (u[1]*v[0]*w[0]+u[0]*v[1]*w[0]+u[0]*v[0]*w[1]) % p
        score = score*direct_path(p, points[n:]) % p
        direction = u[1] if u[0] else p
        corrupt = direction < (p+1)//3
        calls[bool(corrupt)] += 1
        return (score+int(corrupt)) % p

    sample = registered_sampler(core, n, 1, evaluate, rng)
    outputs = []
    for target, wanted in (([(0, 7), (3, 1), (4, 2)], 84),
                           ([(1, 1), (1, 1), (1, prime-2)], 0)):
        before = calls.copy()
        got = corrected_core_value(target, prime, sample, rng)
        assert got == wanted
        delta = calls-before
        outputs.append((got, sum(delta.values()), delta[True]))
    return (n+16)**3, prime, outputs


def registration():
    totals = []
    for side in (5, 8, 11, 13):
        vertices, _, _ = doubled_host(side)
        size = 63*vertices
        schedule = list(registered_moduli(size, side**2, stride=3))
        primes = [prime for _, prime in schedule]
        assert all(registered_prime(size+3*j) == p for j, p in schedule)
        assert len(set(primes)) == len(primes)
        count = factorial(side)
        assert integer_from_residues(primes, [count % p for p in primes]) == count
        totals.append((side, len(primes), primes[0], count))
    assert factorial(13) > totals[-1][2]
    for matrix, expected in (([], 1), ([[0]], 0), ([[1]], 1)):
        assert permanent_from_random_scores(matrix, None, None) == expected
    return totals


def nonplanar_curve(rng):
    """Run a whole corrupted curve on a fully printed, paired K3,3 with its actual registered tail."""
    graph = nx.complete_bipartite_graph(3, 3)
    ports = graph_ports(graph)
    core, fields = mixed_print(ports)
    size = len(fields)
    prime = registered_prime(size)
    words = [w for w in range(512) if accepts(ports, w)]
    assert len(words) == 6
    target = [(1, 1)]*size
    for v in (3, 4, 8):
        target[fields.index(v)] = (1, 0)
    want = reference_score(fields, dict(enumerate(target, 1)), words, prime)
    assert want == 2
    counts, checked = Counter(), []

    def evaluate(p, rows, points):
        if not checked:
            assert len(points) == (size+16)**3 and tuple(rows[:len(core)]) == tuple(core)
            assert max(Counter(abs(v) for row in rows for v in row).values()) == 8
            model, _ = reduced_print(core, range(1, size+1))
            assert len(model.rows) == 6 and all(
                count == 2 for count in Counter(abs(v) for row in model.rows for v in row).values())
            assert not nx.check_planarity(graph)[0]
            checked.append(rows)
        assert rows is checked[0] and p == prime
        core_value = reference_score(fields, dict(enumerate(points[:size], 1)), words, p)
        outer = padding_score(p, points[size:])
        direction = points[0][1] if points[0][0] else p
        corrupt = direction < (p+1)//3
        counts[bool(corrupt)] += 1
        return (core_value*outer+int(corrupt)) % p

    sample = registered_sampler(core, size, 1, evaluate, rng)
    recovered = corrected_core_value(target, prime, sample, rng)
    assert recovered == want
    return size, (size+16)**3, prime, sum(counts.values()), counts[True], recovered


if __name__ == "__main__":
    rng = Random(887231)
    print("Exhaustive pairs of homogeneous directions", uniform_curves(), flush=True)
    print("Fixed cubic host sizes and independently counted matrix faces", host_controls(), flush=True)
    print("Registered fields and integer reconstruction", registration(), flush=True)
    print("Fully printed random queries with direction-dependent errors", complete_print(rng), flush=True)
    if "--nonplanar-curve" in sys.argv:
        print("Full nonplanar K3,3 corrupted curve", nonplanar_curve(Random(12719)), flush=True)
