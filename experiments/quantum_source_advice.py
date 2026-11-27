"""Exact clause, amplitude, light-cone and signed-component controls."""

from collections import Counter, defaultdict
from itertools import product
from math import comb


def bit(word, site):
    return (word >> site) & 1


def forbid_row(sites, row):
    return tuple(-(site + 1) if value else site + 1 for site, value in zip(sites, row))


def parity_packet(left, right, spectator, desired):
    sites = (left, right, spectator)
    return [
        forbid_row(sites, row) for row in product(range(2), repeat=3)
        if row[0] ^ row[1] != desired
    ]


def chain(n, target):
    packets = []
    for i in range(n - 1):
        spectator = i + 2 if i < n - 2 else n - 4
        packets.append(parity_packet(i, i + 1, spectator, bit(target, i) ^ bit(target, i + 1)))
    pin = [forbid_row((0, 1, 3), row) for row in product(range(2), repeat=3)
           if row[0] != bit(target, 0)]
    return packets + [pin]


def false_at(clause, word):
    return not any(bit(word, abs(literal) - 1) == (literal > 0) for literal in clause)


def defects(n, word, target):
    error = word ^ target
    return [bit(error, i) ^ bit(error, i + 1) for i in range(n - 1)] + [error & 1]


def walsh(values):
    result = list(values)
    half = 1
    while half < len(result):
        for block in range(0, len(result), 2 * half):
            for i in range(block, block + half):
                left, right = result[i], result[i + half]
                result[i], result[i + half] = left + right, left - right
        half *= 2
    return result


def packet_and_fourier_control():
    n = 7
    def spectrum(target):
        table = []
        for word in range(1 << n):
            d = defects(n, word, target)
            phase = d[0] * d[1] + d[2] * d[3] * d[6] + d[4] + d[5] * d[6]
            table.append((-1) ** phase)
        return walsh(table)

    reference = spectrum(0)
    assert sum(a * a for a in reference) == 1 << (2 * n)
    for target in range(1 << n):
        packets = chain(n, target)
        clauses = [clause for packet in packets for clause in packet]
        assert len(set(clauses)) == len(clauses) == 4 * n
        assert all(len(set(map(abs, clause))) == 3 for clause in clauses)
        for word in range(1 << n):
            actual = [sum(false_at(clause, word) for clause in packet) for packet in packets]
            assert actual == defects(n, word, target) and (not any(actual)) == (word == target)
        assert spectrum(target) == [
            value * (-1) ** ((target & a).bit_count() % 2) for a, value in enumerate(reference)
        ]


def multiply(amplitude, scalar):
    a, b = amplitude
    c, d = scalar
    return a * c - b * d, a * d + b * c


def rotate_x(state, site, cosine, sine):
    # The common normalizing factor is dropped. The matrix is cosine I + i sine X.
    new = []
    for x, (a, b) in enumerate(state):
        c, d = state[x ^ (1 << site)]
        new.append((cosine * a - sine * d, cosine * b + sine * c))
    return new


def masses(state):
    return [a * a + b * b for a, b in state]


def inhomogeneous_run(n, target, p):
    state = [(1, 0)] * (1 << n)
    for layer in range(p):
        phases = [(3, 4), (4, -3), (-4, 3), (0, 5)]
        for word in range(len(state)):
            amplitude = state[word]
            for i, defect in enumerate(defects(n, word, target)):
                amplitude = multiply(amplitude, phases[(i + layer) % 4] if defect else (5, 0))
            state[word] = amplitude
        for i in range(n):
            cosine, sine = [(3, 4), (4, 3), (-3, 4)][(i + layer) % 3]
            state = rotate_x(state, i, cosine, sine)
    return masses(state)


def circuit_control():
    n, target = 11, 0b10110011010
    for p in [1, 2]:
        prob = inhomogeneous_run(n, target, p)
        total = sum(prob)
        for i in range(p + 1, n):
            assert 2 * sum(a for w, a in enumerate(prob) if bit(w, i)) == total
        for first in range(2 * p + 1):
            sites = list(range(first, n, 2 * p + 1))
            marginals = [sum(a for w, a in enumerate(prob) if bit(w, i)) for i in sites]
            for row in product((0, 1), repeat=len(sites)):
                joint = sum(a for w, a in enumerate(prob)
                            if all(bit(w, i) == v for i, v in zip(sites, row)))
                factor = 1
                for one, v in zip(marginals, row):
                    factor *= one if v else total - one
                assert joint * total ** (len(sites) - 1) == factor


def segment_control():
    n, target, length = 12, 0b110010110101, 3
    state = [(1, 0)] * (1 << n)
    for offset in range(length - 1):
        for left in range(offset, n - 1, length):
            right = left + 1
            for w in range(len(state)):
                if bit(w ^ target, left) != bit(w ^ target, right):
                    state[w] = multiply(state[w], (0, 1))
            state = rotate_x(state, right, 1, -1)
    nonzero = [(w, a) for w, a in enumerate(state) if a != (0, 0)]
    assert len({a for _, a in nonzero}) == 1
    blocks = n // length
    histogram = Counter((w ^ target).bit_count() for w, _ in nonzero)
    assert histogram == {j * length: comb(blocks, j) for j in range(blocks + 1)}
    return dict(sorted(histogram.items()))


def components(n, clauses):
    scopes = defaultdict(list)
    for clause in clauses:
        scope = tuple(sorted(abs(lit) - 1 for lit in clause))
        scopes[scope].append(clause)
    graph = defaultdict(list)
    for sites, packet in scopes.items():
        words = [sum(v << i for i, v in zip(sites, row)) for row in product(range(2), repeat=3)]
        allowed = [w for w in words if not any(false_at(c, w) for c in packet)]
        assert allowed
        for left in sites:
            for right in sites:
                parities = {bit(w, left) ^ bit(w, right) for w in allowed}
                if left < right and len(parities) == 1:
                    value = parities.pop()
                    graph[left].append((right, value))
                    graph[right].append((left, value))
    assigned, result, reference = set(), [], 0
    for root in range(n):
        if root in assigned:
            continue
        todo, part = [(root, 0)], []
        while todo:
            i, value = todo.pop()
            if i in assigned:
                assert bit(reference, i) == value
                continue
            assigned.add(i)
            part.append(i)
            reference |= value << i
            todo.extend((j, value ^ v) for j, v in graph[i])
        result.append(part)
    return result, reference


def field_product(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a = (a << 1) ^ (0b1011 if a & 4 else 0)
        b >>= 1
    return result


def library_control():
    n = 12
    clauses = []
    for j in range(6):
        clauses += parity_packet(2 * j, 2 * j + 1, (2 * j + 2) % n, j & 1)
    clauses.extend([(1, -3, 5), (2, 7, -11), (-4, 8, 9)])
    parts, reference = components(n, clauses)
    assert list(map(len, parts)) == [2] * 6
    masks = set()
    for a, b, c, d in product(range(8), repeat=4):
        signs = 0
        for i in range(6):
            value = field_product(field_product(field_product(a, i) ^ b, i) ^ c, i) ^ d
            signs |= (value & 1) << i
        masks.add(signs)
    for sites in product(range(6), repeat=4):
        if len(set(sites)) == 4:
            assert len({tuple(bit(x, i) for i in sites) for x in masks}) == 16
    component_masks = [sum(1 << i for i in part) for part in parts]
    library = set()
    for seed, flips in product(masks, range(8)):
        word = reference
        for j in range(6):
            if bit(seed, j) ^ bit(flips, j // 2):
                word ^= component_masks[j]
        library.add(word)
    true_words = [w for w in range(1 << n) if not any(false_at(c, w) for c in clauses)]
    assert 1 < len(true_words) < 1 << len(parts)
    for w in true_words:
        score = max(n - 2 * (w ^ v).bit_count() for v in library)
        # Three groups of two components of size 2 give a signed bound of 3 sqrt(8/3).
        assert score >= 0 and 3 * score * score >= 9 * 8
    return len(true_words)


def parity_box(start, desired, translation=0):
    packet = []
    for i, j, k in product(range(2), repeat=3):
        sites = (2 * start + i, 2 * start + 2 + j, 2 * start + 4 + k)
        row = (i ^ j, j ^ k, 1 ^ k ^ i ^ desired)
        actual = [value ^ bit(translation, site) for site, value in zip(sites, row)]
        packet.append(forbid_row(sites, actual))
    return packet


def box_control():
    for desired in (0, 1):
        packet = parity_box(0, desired)
        costs = [sum(false_at(c, x) for c in packet) for x in range(64)]
        for x in range(64):
            triple = (-1) ** desired
            for i in (0, 2, 4):
                triple *= (-1) ** bit(x, i) + (-1) ** bit(x, i + 1)
            assert 8 * costs[x] == 8 - triple
            for a, b, c in product(range(2), repeat=3):
                chosen = (a, 2 + b, 4 + c)
                others = [site ^ 1 for site in chosen]
                sum_cost = 0
                for flags in product(range(2), repeat=3):
                    mask = sum(v << site for site, v in zip(others, flags))
                    sum_cost += costs[x ^ mask]
                assert sum_cost == 8 - (-1) ** (desired + sum(bit(x, i) for i in chosen))


def distinct_scope_control():
    n = 12
    old = [1, 0, 0, 1, 1, 1]
    unshifted = sum((3 * v) << (2 * j) for j, v in enumerate(old))
    histograms = []
    for translation in (0, 0b101101001101):
        target = unshifted ^ translation
        packet_rows = [
            parity_box(j, old[j] ^ old[j + 1] ^ old[j + 2], translation)
            for j in range(len(old) - 2)
        ]
        clauses = [clause for packet in packet_rows for clause in packet]
        raw_parities = {}
        for clause in clauses:
            sites = tuple(sorted(abs(lit) - 1 for lit in clause))
            # Product of the three forbidden signs is the opposite of desired parity.
            raw_parities[sites] = 1 ^ (sum(lit < 0 for lit in clause) % 2)
        boundary_scopes = [(0, 1, 2), (0, 1, 3), (0, 2, 3)]
        bad_seeds = [(a, b) for a, b in product(range(2), repeat=2)
                     if [a, b] != old[:2]]
        for sites, seed in zip(boundary_scopes, bad_seeds):
            row = [seed[i // 2] ^ bit(translation, i) for i in sites]
            clauses.append(forbid_row(sites, row))
        assert len({tuple(sorted(map(abs, c))) for c in clauses}) == len(clauses)
        all_words = range(1 << n)
        assert [w for w in all_words if not any(false_at(c, w) for c in clauses)] == [target]
        parity_words = [w for w in all_words if all(
            sum(bit(w, site) for site in sites) % 2 == d for sites, d in raw_parities.items()
        )]
        assert len(parity_words) == 4 and target in parity_words
        state = [(1, 0)] * (1 << n)
        schedule = [(0, 2, 4), (0, 4, 3), (2, 4, 1), (0, 2, 5)]
        for group in range(3, len(old)):
            for copy in range(2):
                schedule.append((2 * group - 4, 2 * group - 2, 2 * group + copy))
        for left, right, fresh in schedule:
            sites = tuple(sorted((left, right, fresh)))
            desired = raw_parities[sites]
            for w in all_words:
                if sum(bit(w, i) for i in sites) % 2 != desired:
                    state[w] = multiply(state[w], (0, 1))
            state = rotate_x(state, fresh, 1, -1)
        support = [w for w in all_words if state[w] != (0, 0)]
        assert support == parity_words and len({state[w] for w in support}) == 1
        histogram = Counter((w ^ target).bit_count() for w in support)
        assert histogram == {0: 1, 8: 3}
        histograms.append(histogram)
    return dict(sorted(histograms[0].items()))


if __name__ == "__main__":
    packet_and_fourier_control()
    circuit_control()
    print("Segment Hamming distances and multiplicities", segment_control())
    print("Satisfying mixed-residual words checked", library_control())
    box_control()
    print("Distinct-scope segment Hamming multiplicities", distinct_scope_control())
