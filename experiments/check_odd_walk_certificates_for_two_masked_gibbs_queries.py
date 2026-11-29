"""Verify the odd-cycle witness, black-box corruption threshold and native walks."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm

from check_coded_inputs_for_the_physical_gap import proper_loss
from odd_walk_certificates_for_two_masked_gibbs_queries import (
    PhysicalParityWalk, attacks_on_cut, short_walk_or_cut, verify_odd_tapes,
)


def weighted_graphs():
    pairs = list(combinations(range(5), 2))
    tested = walks = cuts = 0
    for mask in range(1, 1 << len(pairs)):
        for target in (0, 1):
            edges = []
            for i, (u, v) in enumerate(pairs):
                if mask & (1 << i):
                    pad = target ^ (u % 3 == 0) ^ (v % 3 == 0)
                    edges.extend([(u, v, pad)] * (i % 3 + 1))
                    if i % 2:
                        edges.append((v, u, pad))
            walk, cut = short_walk_or_cut(edges)
            if walk is not None:
                assert len(walk) <= 18 * ((len(edges) - 1).bit_length() + 1) + 1
                assert verify_odd_tapes(edges.__getitem__, walk) == target
                assert verify_odd_tapes(edges.__getitem__, walk + walk) is None
                walks += 1
            else:
                assert sum(cut[u] != cut[v] for u, v, _ in edges) * 6 >= 5 * len(edges)
                cuts += 1
            tested += 1

    # Many small balls must be removed from an odd cycle in the original weights.
    size = 1025
    edges = [(v, (v + 1) % size, int(v % 2 != ((v + 1) % size) % 2)) for v in range(size)]
    edges += [edges[v] for v in range(0, size, 3)] + [edges[v] for v in range(0, size, 5)]
    walk, cut = short_walk_or_cut(edges)
    assert walk is None
    crossing = sum(cut[u] != cut[v] for u, v, _ in edges)
    assert 5 * len(edges) <= 6 * crossing < 6 * len(edges)
    attacks = 0
    for stride in (1, 2, 4, 9, 17):
        atoms = set(range(0, size, stride))
        mu = {v: F(1, len(atoms)) for v in atoms}
        assert max(mu.values()) <= F(1, 48)
        light, chosen = attacks_on_cut(edges, cut, mu)
        assert sum(mu.get(v, 0) for v in chosen) <= F(1, 3)
        assert sum(mu.get(v, 0) for v in light) * F(5, 8) <= F(5, 16)
        changed = sum((u in chosen) != (v in chosen) for u, v, _ in edges)
        assert F(changed, len(edges)) >= F(25, 48)
        assert F(5, 8) * F(crossing, len(edges)) >= F(25, 48)
        attacks += 1
    return tested, walks, cuts, crossing, len(edges), attacks


def tag_transition(left, right, negative, steps):
    return F(1, 3) + (-negative) ** steps * (int(left == right) - F(1, 3))


def physical_walks():
    states = list(product(range(2), range(2), range(3)))
    bad_sets = [mask for mask in range(1 << len(states)) if mask.bit_count() <= 4]
    worst = {}
    actual = inverses = noisy_tapes = 0
    for decorated in (False, True):
        walk = PhysicalParityWalk(2, 2, decorated)
        printing = walk.printing
        for q in states:
            a, b, tag = q
            loss = min(proper_loss(printing.printer.source((a, b)), w) for w in range(32))
            assert loss == 2 * (a ^ b)
            recovered = printing.seed_from_rows(0, 4, lambda i: printing.row(q, i))
            assert recovered == q
            inverses += 1
        for x in (0, 1, 4, 5):
            target = 1 ^ (x.bit_count() % 2)
            for negative in (F(1, 32), F(1, 8), F(5, 16)):
                transitions = []
                for i, q in enumerate(states):
                    for j, nxt in enumerate(states):
                        left, right = x & 1, (x >> 2) & 1
                        c, d = q[0] ^ nxt[0] ^ left, q[1] ^ nxt[1] ^ right
                        u, v, pad = walk.step(x, 4, q, (c, d), nxt[2])
                        assert (u, v) == (q, nxt)
                        assert (u[0] == u[1]) ^ (v[0] == v[1]) ^ pad == target
                        # Packet noise is fair with probability 15/16 and zero otherwise.
                        packet = F(15, 64) + F(int((c, d) == (0, 0)), 16)
                        mass = packet * tag_transition(q[2], nxt[2], negative, 1) / len(states)
                        transitions.append((i, j, mass))
                        actual += 1
                assert sum(w for _, _, w in transitions) == 1
                assert all(sum(w for i, _, w in transitions if i == v) == F(1, 12)
                           for v in range(12))
                den = lcm(*(mass.denominator for _, _, mass in transitions))
                integer = [(i, j, int(mass * den)) for i, j, mass in transitions]
                most_flips = max(sum(w for i, j, w in integer if ((mask >> i) ^ (mask >> j)) & 1)
                                 for mask in bad_sets)
                worst[x, negative] = 1 - F(most_flips, den)
                assert worst[x, negative] >= (1 + (1 - 8 * max(negative, F(1, 16))) / 9) / 2
            # On every self-loop, one bad private suffix certifies the wrong answer.
            for q in states:
                _, _, pad = walk.step(x, 4, q, (x & 1, (x >> 2) & 1), q[2])
                for suffix in range(32):
                    tape = [(q, q, pad ^ (suffix == 0))]
                    assert verify_odd_tapes(tape.__getitem__, [(0, False)]) == (target ^ (suffix == 0))
                    noisy_tapes += 1
    for x in (0, 1, 4, 5):
        assert worst[x, F(1, 8)] == F(1, 2)
        assert worst[x, F(5, 16)] == F(5, 12)
    for mask in bad_sets:
        disagree = sum(((mask >> i) ^ (mask >> j)) & 1 for i, j in product(range(12), repeat=2))
        error = F(disagree, 144)
        assert 1 - error >= F(5, 9)
        assert (1 - error) * F(31, 32) + error * F(1, 32) > F(1, 2)
    for lam, steps, expected in [(F(5, 16), 3, F(555, 1024)), (F(1, 8), 3, F(71, 128))]:
        # Multiply the actual stationary tag transition independently of the spectral formula.
        one = [[tag_transition(i, j, lam, 1) for j in range(3)] for i in range(3)]
        mat = [[F(i == j) for j in range(3)] for i in range(3)]
        for _ in range(steps):
            mat = [[sum(mat[i][k] * one[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        assert sum(mat[i][j] for i, j in product(range(3), repeat=2)
                   if (i == 0) == (j == 0)) / 3 == expected
    return actual, inverses, noisy_tapes, len(bad_sets), worst[1, F(1, 8)], worst[1, F(5, 16)]


def hidden_table_samples():
    checked = labels = 0
    for k, n in ((3, 3), (4, 3), (8, 2)):
        all_edges = list(product(range(k), repeat=2))
        odd = 0
        for tape in product(all_edges, repeat=n):
            # Brute-force both hidden bit functions and both possible shift labels.
            values = Counter(sum((1 << j) * (((f >> u) ^ (f >> v)) & 1)
                                 for j, (u, v) in enumerate(tape)) for f in range(1 << k))
            flipped = Counter({key ^ ((1 << n) - 1): count for key, count in values.items()})
            has_odd = not any(all(((f >> u) ^ (f >> v)) & 1 for u, v in tape)
                              for f in range(1 << k))
            assert (values == flipped) == (not has_odd)
            assert not has_odd or not values.keys() & flipped.keys()
            labels += len(values) + len(flipped)
            odd += has_odd
            checked += 1
        rate = F(odd, len(all_edges) ** n)
        assert rate >= 1 - (1 - F(1, k)) ** n
        if 2 * n < k:
            ratio = F(2 * n, k)
            assert rate <= ratio / (1 - ratio * ratio)
    # Two atoms of mass 1/2 protect the truthful replies against deterministic changes.
    masks = [i for i in range(4) if F(i.bit_count(), 2) <= F(1, 3)]
    assert masks == [0]
    assert short_walk_or_cut([(0, 1, 0), (1, 0, 0)])[0] is None
    return checked, labels


def finite_triangle_free_print():
    # The nonzero columns (x,x^3) in GF(512)^2 yield a literal triangle-free tag walk.
    powers = [1]
    for _ in range(510):
        value = powers[-1] << 1
        powers.append(value ^ 529 if value & 512 else value)  # X^9 + X^4 + 1
    assert len(set(powers)) == 511 and all(0 < v < 512 for v in powers)
    cols = [x | (powers[3 * j % 511] << 9) for j, x in enumerate(powers)]
    spectrum = [0] * (1 << 18)
    for v in cols:
        spectrum[v] = 1
    step = 1
    while step < len(spectrum):
        for i in range(0, len(spectrum), 2 * step):
            for j in range(i, i + step):
                a, b = spectrum[j], spectrum[j + step]
                spectrum[j], spectrum[j + step] = a + b, a - b
        step *= 2
    assert spectrum[0] == len(cols)
    extremum = max(abs(v) for v in spectrum[1:])
    assert 8 * extremum < len(cols)
    # Duplicate one generator for an exactly nine-bit neighbor choice.
    duplicated = max(abs(v + (-1 if (h & cols[0]).bit_count() % 2 else 1))
                     for h, v in enumerate(spectrum) if h)
    assert 8 * duplicated < 512
    pairs = {a ^ b: (a, b) for a, b in combinations(cols, 2)}
    assert not set(cols).intersection(pairs) and len(pairs) == 511 * 510 // 2
    first = cols[0]
    second, third = next((a, b) for a, b in pairs.values() if a != first and b != first
                         and (first ^ a ^ b) in pairs)
    five = (first, second, third) + pairs[first ^ second ^ third]
    assert len(set(five)) == 5
    checked = 0
    for decorated in (False, True):
        walk = PhysicalParityWalk(2, 18, decorated)
        for x in (0, 1, 4, 5):
            edges = []
            current = (0, 0, 0)
            for j, change in enumerate(five):
                noise = (0, 0) if j < 4 else (x & 1, (x >> 2) & 1)
                edge = walk.step(x, 4, current, noise, current[2] ^ change)
                edges.append(edge)
                current = edge[1]
                assert walk.printing.seed_from_rows(
                    0, 4, lambda i: walk.printing.row(current, i)) == current
            assert verify_odd_tapes(edges.__getitem__, [(i, False) for i in range(5)]) == 1 ^ (x.bit_count() % 2)
            checked += 1
    return len(cols), len(spectrum), extremum, duplicated, len(pairs), checked


if __name__ == "__main__":
    print("Weighted graph, certificate, two-color and diffuse attack checks:", weighted_graphs())
    print("Physical transitions, inverse readouts, noisy tapes and complete error sets:", physical_walks())
    print("Sampled hidden-table graphs and signed support entries:", hidden_table_samples())
    print("Triangle-free degree, characters, original and duplicated bias numerators, pair sums and five-cycles:",
          finite_triangle_free_print())
