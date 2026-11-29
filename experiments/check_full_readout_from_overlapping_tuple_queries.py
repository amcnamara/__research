"""Verify interrogation optima by direct state discrimination and native sign oracles."""

from itertools import combinations, product
from math import ceil, pi, sin, sqrt
from random import Random

import numpy as np

from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from disjoint_switches_for_almost_regular_half_clique import addressed_permission
from full_readout_from_overlapping_tuple_queries import (
    TupleInterrogation, one_scope_nonadaptive, spectral_success,
)
from negative_span_witnesses_on_local_tuple_permissions import TuplePermissions


def discrimination(oracle, mixture):
    energy = sum(p * oracle.energy(pattern) for pattern, p in mixture)
    assert abs(sum(energy) - 1) < 1e-10
    expected = spectral_success(energy)
    states = oracle.translated_states(mixture)
    u, singular, vh = np.linalg.svd(states, full_matrices=False)
    rank = singular > 1e-9
    assert np.max(abs(np.sum(states ** 2, axis=1) - 1)) < 1e-9
    measurement = u[:, rank] @ vh[rank]
    correct = np.einsum("ij,ij->i", states, measurement) ** 2
    assert np.max(abs(correct - expected)) < 1e-9
    # Independently certify optimality of the POVM for these actual states.
    root = singular[rank] / sqrt(oracle.size)
    dual = np.diag(root * sum(root) / oracle.size)
    assert abs(np.trace(dual) - expected) < 1e-9
    for state in u[:, rank] * singular[rank]:
        residual = dual - np.outer(state, state) / oracle.size
        assert min(np.linalg.eigvalsh(residual)) > -1e-9
    return expected, oracle.size, states.size


def arbitrary_layouts():
    rng = Random(3033)
    menus = certificates = amplitudes = phases = 0
    for q, scopes in ((2, ((0, 1), (1, 2))), (3, ((0,), (0, 1))),
                      (2, ((0, 1), (1, 2), (0, 2))), (2, ((), (0,), (0,)))):
        oracle = TupleInterrogation(TuplePermissions(scopes, q))
        for cap in range(3):
            patterns = list(oracle.patterns(cap))
            for _ in range(7):
                selected = rng.sample(patterns, min(len(patterns), 1 + rng.randrange(6)))
                weights = [rng.randrange(1, 10) for _ in selected]
                mixture = [(t, w/sum(weights)) for t, w in zip(selected, weights, strict=True)]
                value, count, cells = discrimination(oracle, mixture)
                assert value <= oracle.full_tuple_dimension(cap) / oracle.size + 1e-8
                certificates += count
                amplitudes += cells
                menus += 1
            # Prepare one Fourier character per coverable mask and apply all its named reads.
            vectors = []
            for freq in oracle.words:
                support = {v for v, k in zip(oracle.sites, freq, strict=True) if k}
                covers = (subset for r in range(min(cap, len(scopes)) + 1)
                          for subset in combinations(range(len(scopes)), r))
                chosen = next((s for s in covers if support <= {v for g in s for v in scopes[g]}), None)
                if chosen is None:
                    continue
                charged = {}
                for v in support:
                    charged[v] = next(g for g in chosen if v in scopes[g])
                row = []
                for word in oracle.words:
                    replies = {g: {v: word[oracle.position[v]] for v in scopes[g]} for g in chosen}
                    index = sum(freq[oracle.position[v]] * replies[g][v] for v, g in charged.items())
                    direct = sum(a * b for a, b in zip(freq, word, strict=True))
                    assert (index - direct) % q == 0
                    row.append(np.exp(2j * pi * index / q))
                    phases += 1
                vectors.append(row)
            assert len(vectors) == oracle.full_tuple_dimension(cap)
            fourier = np.array(vectors)
            full = fourier.conj().T @ fourier / sqrt(oracle.size * len(vectors))
            assert np.max(abs(np.sum(abs(full) ** 2, axis=0) - 1)) < 1e-9
            assert np.max(abs(abs(np.diag(full)) ** 2 - len(vectors) / oracle.size)) < 1e-9
    return menus, certificates, amplitudes, phases


def exact_endpoints():
    words = optima = small_states = thresholds = 0
    for size in range(2, 10):
        oracle = TupleInterrogation(TuplePermissions(((0,),), size))
        for cap in range(size//2 + 2):
            expected, used, active = one_scope_nonadaptive(size, cap)
            subsets = list(combinations(range(size), used))
            mixture = [(p, active / len(subsets)) for p in subsets] + [((), 1 - active)]
            energy = sum(p * oracle.energy(t) for t, p in mixture)
            assert abs(spectral_success(energy) - expected) < 1e-9
            assert max(energy[1:]) - min(energy[1:]) < 1e-9
            # The tangent inequality proves global optimality over every signed query pattern.
            reachable = energy > 1e-12
            bound = sum(np.sqrt(energy[reachable]))
            for pattern in oracle.patterns(cap):
                candidate = oracle.energy(pattern)
                assert sum(candidate[~reachable]) < 1e-9
                assert sum(candidate[reachable] / np.sqrt(energy[reachable])) <= bound + 1e-9
                words += 1
            if size <= 5:
                probability, count, _ = discrimination(oracle, mixture)
                assert abs(probability - expected) < 1e-9
                small_states += count
            optima += 1
    for size in range(2, 513):
        first = ceil((size - sqrt(size)) / 2)
        assert one_scope_nonadaptive(size, first)[0] > 1 - 1e-12
        assert one_scope_nonadaptive(size, first - 1)[0] < 1 - 1e-12
        thresholds += 1
    shared = TupleInterrogation(TuplePermissions(((0, 1), (1, 2)), 2))
    mixture = [((j,), 1/8) for j in range(8)]
    expected, _, _ = discrimination(shared, mixture)
    assert abs(expected - (3 + 2*sqrt(2))/8) < 1e-10
    energy = sum(p * shared.energy(t) for t, p in mixture)
    live = energy > 1e-12
    for t in shared.patterns(1):
        e = shared.energy(t)
        assert sum(e[~live]) < 1e-12
        assert sum(e[live] / np.sqrt(energy[live])) <= sum(np.sqrt(energy[live])) + 1e-10
    assert shared.full_tuple_dimension(1) == 6 and shared.full_tuple_dimension(2) == 8
    return words, optima, small_states, thresholds, expected


def encode(row, width):
    mask = (1 << width) - 1
    return sum((v & mask) << (width * i) for i, v in enumerate(row))


def literal_oracles():
    rng = Random(73033)
    phases = checked_rows = direct_words = adaptive_words = 0
    for size in (2, 4, 8, 16):
        side = max(4, 2*(size - 1))
        ports = tuple((i, side - 1) for i in range(size))
        edges = list(combinations(range(side), 2))
        indices = [edges.index(e) for e in ports]
        native = PermissionHost(side, side//2) if side <= 6 else None
        width = (30000 * side * side).bit_length() + 1
        basis = [0, *(1 << i for i in range(3*width)),
                 *(rng.randrange(1 << (3*width)) for _ in range(24))]
        clauses = []
        for j in indices:
            encodings = []
            for bit in (0, 1):
                _, rows, _ = addressed_permission(side, j, bit, 0)
                if native:
                    bits = [0] * len(edges)
                    bits[j] = bit
                    actual = list(native.printed_permissions(bits))
                    assert rows == actual[8*j:8*j + 8]
                    checked_rows += len(rows)
                encodings.append(encode(rows[-1], width))
            clauses.append(encodings)
        for hidden in range(size):
            changed = []
            for a, (zero, one) in enumerate(clauses):
                answer = one if hidden == a else zero
                for mask in basis:
                    constant = (mask & zero).bit_count() % 2
                    sensitive = (mask & (zero ^ one)).bit_count() % 2
                    assert (mask & answer).bit_count() % 2 == constant ^ (sensitive & (a == hidden))
                    phases += 1
                selected_bit = (zero ^ one) & -(zero ^ one)
                changed.append(-1 if (answer ^ zero) & selected_bit else 1)
            state = np.ones(size) / sqrt(size)
            state *= changed
            state = 2 * np.mean(state) - state
            if size >= 4:
                assert abs(state[hidden] ** 2 - one_scope_nonadaptive(size, 1)[0]) < 1e-10
            direct_words += 1
            if size == 16:
                # Three adaptive oracle calls give certainty with one known idle address.
                marked_amplitude = sin(pi/14)
                initial = np.array([marked_amplitude] * size + [sqrt(1-size*marked_amplitude**2)])
                state = initial.copy()
                for _ in range(3):
                    state[hidden] *= -1
                    state = 2*np.dot(initial, state)*initial - state
                assert abs(state[hidden] ** 2 - 1) < 1e-10
                adaptive_words += 1
    return phases, checked_rows, direct_words, adaptive_words


if __name__ == "__main__":
    print("parallel menus, PSD certificates, amplitudes, named whole-tuple phases",
          arbitrary_layouts(), flush=True)
    print("pattern tangents, exact optima, direct optimal states, certainty thresholds, shared-pair optimum",
          exact_endpoints(), flush=True)
    print("literal phase toggles, materialized rows, physical one-call guesses, adaptive exact words",
          literal_oracles())
