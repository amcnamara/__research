"""Replay the mixed-state tests, coherent flags, numbered rows and hidden-range hybrids."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial, sqrt
from random import Random

import numpy as np

from check_three_gibbs_levels_on_adjacent_sat_restrictions import check_literal_block, weighted_min
from coherent_exclusion_on_sibling_energy_queries import (
    BASE_COLUMNS, TABLES, PhysicalTernaryBank, affine_garbage_alignment, cycle_endpoint, decoder_histogram,
    enumerated_cycle_words, exact_deterministic_exclusions, inverse_flag_trial, local_table,
    missing_pairs, swap_statistics, witness_from_flags,
)
from intersecting_physical_queries_on_sat_restrictions import cycle_clauses
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY, energy_interval


def hadamard(size):
    return np.array([[(-1) ** ((x & y).bit_count()) for y in range(size)]
                     for x in range(size)]) / sqrt(size)


def flagged_circuit(tables, extra_phases=None):
    """Run the isotropic table register, two table copies, inverse table XOR and final H's."""
    left, right = tables
    size = len(left)
    state = np.zeros((size, TABLES, TABLES, TABLES), complex)
    initial = hadamard(size)[:, 0]
    for w, d in enumerate(left):
        for e in range(TABLES):
            state[w, d, e, e] = initial[w] / sqrt(TABLES)
    for w, d in enumerate(right):
        state[w] = state[w][:, :, np.arange(TABLES) ^ d]
        if extra_phases is not None:
            state[w] *= extra_phases[w].conjugate()
    state = np.tensordot(hadamard(size), state, axes=(1, 0))
    assert abs(np.linalg.norm(state) - 1) < 1e-12
    return abs(state[0, :, :, 0]) ** 2


def printed_flags():
    physical = rows = flags = phases = 0
    for decorated in (False, True):
        bank = PhysicalTernaryBank(2, decorated)
        size = 1 << bank.bits
        for symbol, layout in enumerate(bank.layouts):
            low, high = energy_interval(layout, weighted_min(layout.weighted), decorated)
            assert [layout.symbol(x, decorated) for x in (low - ACCURACY, high + ACCURACY)] == [symbol] * 2
            native = bank.native[symbol]
            for block in range(bank.bits + 1):
                physical += check_literal_block(native, block)
                helper = native.row(block * bank.block_size + 4)[2]
                assert helper > native.anchor
                assert sum(abs(v) == helper for j in range(bank.block_size)
                           for v in native.row(block * bank.block_size + j)) == 1
        decoded = []
        for tag in range(size):
            visible = bank.tag_from_rows(lambda index: bank.row(tag, index))
            assert visible == tag
            decoded.append(visible)
            native = bank.native[bank.reply(tag)]
            for j in range(bank.block_size * (bank.bits + 1)):
                old = native.row(j)
                block = j // bank.block_size
                helper = native.row(block * bank.block_size + 4)[2]
                expected = tuple(-v if abs(v) == helper and (tag >> block) & 1 else v for v in old)
                assert bank.row(tag, j) == expected
                rows += 1
        for left, right in product((0, 1), repeat=2):
            labels = [[local_table((w & 3) ^ bit, role) for w in decoded]
                      for role, bit in enumerate((left, right))]
            counted = decoder_histogram(left, right)
            actual = flagged_circuit(labels)
            zeros = set()
            for d, e in product(range(TABLES), repeat=2):
                expected = Fraction(counted[d, e] ** 2, 16 * TABLES)
                assert abs(actual[d, e] - float(expected)) < 1e-13
                if expected:
                    zeros.update(missing_pairs(d, e))
                flags += 1
            assert 2 * left + right not in zeros and len(zeros) == 2
            assert abs(actual.sum() - 1/32) < 1e-13
            for w in decoded:
                j = bank.reply(w)
                assert tuple((table[w] >> j) & 1 for table in labels) == (left, right)
                phases += 1
            assert flagged_circuit(labels, [(-1) ** ((w >> 2) & 1) for w in decoded]).sum() < 1e-24
    return physical, rows, flags, phases


def blocks(amplitudes):
    return amplitudes @ amplitudes.conj().transpose(0, 2, 1)


def amplitude_fixture(rng, symbols, truth, error, garbage):
    arr = rng.normal(size=(TABLES, len(symbols), garbage)) + 1j * rng.normal(
        size=(TABLES, len(symbols), garbage))
    bad = np.array([[(d >> j) & 1 != truth for j in symbols] for d in range(TABLES)])
    arr[bad] *= sqrt(error) / np.linalg.norm(arr[bad])
    arr[~bad] *= sqrt(1 - error) / np.linalg.norm(arr[~bad])
    return arr


def projected_density_filter(amplitudes, table):
    """Prepare a purification, swap the public and table registers, undo and project."""
    d, sites, ancilla = amplitudes.shape
    output = np.zeros((sites, sites), complex)
    for j in range(sites):
        state = np.zeros((d, sites, ancilla, d, sites), complex)
        state[:, :, :, table, j] = amplitudes
        swapped = state.transpose(3, 4, 2, 0, 1)
        cleaned = np.tensordot(amplitudes.conj(), swapped, axes=((0, 1, 2), (0, 1, 2)))
        output[:, j] = cleaned[table]
    return output


def noncommuting_control():
    rng = np.random.default_rng(849357)
    protected = comparisons = filters = 0
    for size, a, e0, e1 in product((2, 5, 8), range(4), (0., 1/1024, 1/16), (0., 1/2048, 1/4)):
        symbols = rng.integers(3, size=size)
        amps = [amplitude_fixture(rng, symbols, value, er, g)
                for value, er, g in ((a >> 1, e0, 2), (a & 1, e1, 3))]
        first, second = map(blocks, amps)
        weights, scores = swap_statistics(first, second)
        total = weights.sum()
        assert np.min(weights) > -1e-12 and max(scores) + 1e-12 >= total/4
        assert scores[a] <= (sqrt(e0) + sqrt(e1))**2 + 1e-12
        if total/4 > (sqrt(e0) + sqrt(e1))**2:
            assert max(range(4), key=scores.__getitem__) != a
            protected += 1
        actual = np.einsum("dij,eji->de", first, second @ second).real / TABLES
        assert actual.sum() + 1e-12 >= (total / TABLES)**2
        if not e0 and not e1:
            assert sum(actual[d, e] for d, e in product(range(TABLES), repeat=2)
                       if a in missing_pairs(d, e)) < 1e-13
        if size == 2:
            swap = np.eye(size**2).reshape((size,)*4).transpose(0, 1, 3, 2).reshape((size**2,)*2)
            for d, e in product(range(TABLES), repeat=2):
                direct = np.trace(swap @ np.kron(first[d], second[e]))
                assert abs(direct - weights[d, e]) < 1e-12
                comparisons += 1
            for e in range(TABLES):
                assert np.max(abs(projected_density_filter(amps[1], e) - second[e])) < 1e-13
                filters += 1
    return protected, comparisons, filters


def measured_samples():
    outcomes = []
    for size in (4, 8, 16, 64, 256):
        truth_laws = []
        for a in range(4):
            labels = [[local_table((w & 3) ^ bit, s) for w in range(size)]
                      for s, bit in enumerate(divmod(a, 2))]
            counts = Counter(zip(*labels))
            laws = [Counter(row) for row in labels]
            exact = Counter()
            for d, e in product(range(TABLES), repeat=2):
                both = counts[d, e]
                exact[True, d, e] = Fraction(both, size ** 2)
                exact[False, d, e] = Fraction(laws[0][d] * laws[1][e] - both, size ** 2)
            assert sum(exact.values()) == 1
            truth_laws.append(exact)
            mass = dict.fromkeys(range(size), Fraction(1, size))
            fractions = exact_deterministic_exclusions(mass, *labels)
            assert sorted(fractions) == [0, 0, Fraction(1, 2), Fraction(1, 2)] and fractions[a] == 0
        # On repeated / distinct opaque names the table pair is the remaining sufficient statistic.
        success = 1 - sum(min(p[o] for p in truth_laws) for o in truth_laws[0]) / 4
        assert success == Fraction(3, 4) + Fraction(1, 2 * size)
        outcomes.append((size, success))
    return outcomes


def range_hybrids():
    patterns = verified = 0
    for parity in (0, 1):
        for step in range(5):
            support = Counter()
            for names in permutations(range(8)):
                left = names[::2]
                right = tuple(names[2 * (v ^ parity) + int((v ^ parity) >= step)] for v in range(4))
                support[left + right] += 1
            assert len(support) == factorial(8) // factorial(step)
            assert set(support.values()) == {factorial(step)}
            for key in support:
                left, right = key[:4], key[4:]
                assert all((left[u] == right[v]) == (u < step and v == (u ^ parity))
                           for u, v in product(range(4), repeat=2))
                if step == 4:
                    for a in (0, 1):
                        b = a ^ parity
                        for u in range(4):
                            v = right.index(left[u])
                            symbol = BASE_COLUMNS[u ^ a].index(0)
                            d, e = local_table(u, 0), local_table(v, 1)
                            assert ((d >> symbol) & 1, (e >> symbol) & 1) == (a, b)
                            verified += 1
                patterns += 1
    return patterns, verified


def garbage_channels():
    rng = np.random.default_rng(320713)
    systems = ((), (0,), (1,), (3,), (1, 2), (1, 4), (1, 2, 3), (2, 4), (3, 5), (1, 2, 4))
    def read(rows, x):
        return sum(((mask & x).bit_count() % 2) << i for i, mask in enumerate(rows))
    aligned = channels = 0
    for left, right in product(systems, repeat=2):
        shared, maps, optimum = affine_garbage_alignment(left, right)
        law = np.zeros((1 << len(right), 1 << len(left)))
        inner = 0.
        common_mask = (1 << shared) - 1
        a, b = (len(transform) - shared for transform in maps)
        for x in range(8):
            g, h = read(left, x), read(right, x)
            law[h, g] += 1/8
            p, q = read(maps[0], g), read(maps[1], h)
            assert p & common_mask == q & common_mask
            p, q = p >> shared, q >> shared
            overlap = sum((-1) ** (((p ^ q) & w).bit_count()) for w in range(1 << min(a, b)))
            inner += overlap / (8 * sqrt(1 << (a + b)))
            aligned += 1
        assert abs(inner*inner/4 - float(optimum)) < 1e-12
        assert abs(np.linalg.svd(law, compute_uv=False).sum()**2/4 - float(optimum)) < 1e-12
        # Independent local isometries followed by a partial trace include nonunitary channels.
        for kept in (1, 2, 4):
            env = max(1, max(law.shape) // kept)
            def isometry(n):
                sample = rng.normal(size=(kept * env, n)) + 1j*rng.normal(size=(kept * env, n))
                return np.linalg.qr(sample)[0]
            channel = isometry(law.shape[0]) @ law @ isometry(law.shape[1]).conj().T
            residual = np.trace(channel.reshape(kept, env, kept, env), axis1=0, axis2=2)
            assert np.linalg.norm(residual)**2/4 <= float(optimum) + 1e-12
            channels += 1
    for size in (16, 128):
        common = tuple(1 << j for j in range(size))
        assert affine_garbage_alignment(common, common)[2] == Fraction(1, 4)
        assert affine_garbage_alignment(common, tuple(x << size for x in common))[2] == Fraction(1, 4 << (2*size))
    nonlinear = 0
    for labels_left, labels_right in product(range(2, 6), repeat=2):
        for _ in range(3):
            left = rng.integers(labels_left, size=61)
            right = rng.integers(labels_right, size=61)
            width = max(labels_left, labels_right)
            law = np.zeros((width, width))
            for g, h in zip(left, right):
                law[h, g] += 1 / len(left)
            u, singular, vh = np.linalg.svd(law)
            overlap = sum(np.vdot(vh[:, g], u.conj().T[:, h]) for g, h in zip(left, right)) / len(left)
            assert abs(overlap - singular.sum()) < 1e-12
            nonlinear += 1
    return aligned, channels, nonlinear


def rescored_cycles():
    rng = Random(213849)
    flags = trials = passes = negatives = 0
    for length in (3, 5, 13, 31):
        for signs in (0, 1, 3, rng.randrange(1 << length)):
            rows = cycle_clauses(signs, length)
            originals = enumerated_cycle_words(rows, length + 1)
            def trial(switch, sites):
                nonlocal flags, trials
                values = [cycle_endpoint(switch, sites, side, originals) for side in (0, 1)]
                pair = inverse_flag_trial(decoder_histogram(*values), rng)
                trials += 1
                if pair is not None:
                    flags += 1
                    assert 2 * values[0] + values[1] not in missing_pairs(*pair)
                return pair
            word = witness_from_flags(rows, length + 1, trial)
            assert (word is not None) == bool(originals)
            if word is None:
                negatives += 1
            else:
                assert word in originals and all(any(word[abs(v)-1] == (v > 0) for v in c) for c in rows)
                passes += 1
    return trials, flags, passes, negatives


if __name__ == "__main__":
    print("Base numbered rows, switched rows, circuit flag cells, actual thermal decodings", printed_flags())
    print("Protected mixed tests, explicit SWAP expectations, purification-filter blocks", noncommuting_control())
    print("Best exclusion from two ordinary samples on opaque banks", measured_samples())
    print("Distinct hybrid tables tested and matched native-symbol comparisons", range_hybrids())
    print("Linear residual alignments, independent garbage channels and nonlinear optima", garbage_channels())
    print("Finite flag trials, successful exclusions, verified words, UNSAT controls", rescored_cycles())
