"""Exact finite comparisons for sparse Fourier tests and their genuine XOR circuits."""

from collections import Counter
from itertools import combinations, product
from random import Random

from fourier_moments_on_canonical_xor_trees import (
    CharacterCircuit, CharacterProof, failure_terms, fwht, localized_numerator, sumsets,
)


def character(mask, word):
    return (-1) ** ((mask & word).bit_count() % 2)


def fails(row, word):
    return all((word >> (abs(v)-1)) & 1 == (v < 0) for v in row)


def compare_named_products():
    stats = Counter()
    rng = Random(731)
    for q, degree in ((3, 4), (5, 6), (6, 8), (7, 4), (12, 4)):
        units = {1 << j for j in range(q)}
        letters = {0} | units | {rng.randrange(1 << q) for _ in range(3)}
        levels = sumsets(letters, degree)
        circuit = CharacterCircuit(q, levels[-1])
        supports = [0]+[1 << j for j in range(q)]
        depths = [0]*len(supports)
        for a, b in circuit.gates:
            assert not supports[a] & supports[b]
            supports.append(supports[a] | supports[b])
            depths.append(1+max(depths[a], depths[b]))
        assert all(supports[w] == u for u, w in circuit.wires.items())
        assert max(depths) <= (q-1).bit_length()
        assert len(circuit.gates) <= (q-1)*len(levels[-1])
        words = range(1 << q) if q <= 7 else [rng.randrange(1 << q) for _ in range(24)]
        for word in words:
            output = [1]+[character(1 << j, word) for j in range(q)]
            for a, b in circuit.gates:
                output.append(output[a]*output[b])
            assert all(output[w] == character(mask, word) for mask, w in circuit.wires.items())
            stats["literal wire values"] += len(output)
        proof = CharacterProof(circuit)
        basis = sorted(levels[degree//2])
        for i, u in enumerate(basis):
            for v in basis[i:]:
                assert proof.product(u, v) <= 3*(q-1)
                stats["PSD matrix pairs"] += 1
        for sites in combinations(range(q), 3):
            a, b, c = (1 << j for j in sites)
            for tau in levels[degree-3]:
                for part in (0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c):
                    lhs, rhs = part & a, part & (b | c)
                    assert proof.product(tau, lhs) <= 3*(q-1)
                    assert proof.product(rhs & b, rhs & c) <= 3*(q-1)
                    assert proof.product(tau ^ lhs, rhs) <= 3*(q-1)
                    stats["localized products"] += 1
        stats.update(proof.gram.counts)
        stats["real XOR gates"] += len(circuit.gates)
    return stats


def signed_moments():
    stats = Counter()
    rng = Random(912)
    for q in (3, 4, 5, 6):
        n = 1 << q
        weights = [rng.randrange(0, 12) for _ in range(n)]
        weights[0] = -19
        weights[1] = 28
        moment = fwht(weights)
        assert moment[0] == sum(weights) > 0
        for x in range(n):
            for u in range(n):
                observed = sum(moment[u ^ v]*character(v, x) for v in range(n))
                assert observed == n*weights[x]*character(u, x)
                stats["Walsh eigenvector cells"] += 1
        assert min(fwht(moment)) == n*min(weights) < 0
        for s in combinations(range(1, q+1), 3):
            for signs in product((-1, 1), repeat=3):
                row = tuple(v*sign for v, sign in zip(s, signs))
                bad = [x for x in range(n) if fails(row, x)]
                assert len(bad) == n//8
                terms = failure_terms(row)
                for x in range(n):
                    assert sum(c*character(a, x) for a, c in terms) == 8*fails(row, x)
                    stats["unsigned and signed atom checks"] += 1
                for tau in range(n):
                    direct = sum(weights[x]*character(tau, x) for x in bad)
                    assert localized_numerator(moment, row, tau) == 8*direct
                    stats["exact localizations"] += 1
    return stats


def original_circuit_pullback():
    rng = Random(83)
    stats = Counter()
    q = 8
    supports = [0]+[1 << j for j in range(q)]
    gates = []
    for _ in range(21):
        a, b = (rng.randrange(len(supports)) for _ in range(2))
        negative = rng.randrange(2)
        gates.append((a, b, negative))
        supports.append(supports[a] ^ supports[b])
    offsets = [0]*(q+1)
    for a, b, negative in gates:
        offsets.append(offsets[a] ^ offsets[b] ^ negative)
    rows = [(-1, 2, 3), (2, -3, 5), (4, -6, -8), (7, 2, 1)]
    weights = [0 if any(fails(r, x) for r in rows) else rng.randrange(1, 13)
               for x in range(1 << q)]
    assert 0 < sum(bool(w) for w in weights) < 1 << q
    all_moments = fwht(weights)
    name_values = []
    for word in range(1 << q):
        values = [1]+[character(1 << j, word) for j in range(q)]
        for a, b, negative in gates:
            values.append(values[a]*values[b]*(-1)**negative)
        name_values.append(values)
    for degree in (4, 6, 8):
        levels = sumsets(supports, degree)
        for row in rows:
            for shift in levels[degree-3]:
                assert localized_numerator(all_moments, row, shift) == 0
                stats["positive-law shifted rows"] += 1
        for _ in range(160):
            poly = []
            aggregated = Counter()
            for _ in range(8):
                names = tuple(rng.randrange(len(supports)) for _ in range(rng.randrange(degree//2+1)))
                coefficient = rng.randint(-6, 6)
                poly.append((coefficient, names))
                mask, sign = 0, coefficient
                for wire in names:
                    mask ^= supports[wire]
                    sign *= (-1)**offsets[wire]
                aggregated[mask] += sign
            fourier_gram = sum(c*d*all_moments[u ^ v] for u, c in aggregated.items()
                               for v, d in aggregated.items())
            literal = 0
            for word, weight in enumerate(weights):
                value = 0
                for coefficient, names in poly:
                    term = coefficient
                    for wire in names:
                        term *= name_values[word][wire]
                    value += term
                literal += weight*value*value
            assert fourier_gram == literal >= 0
            stats["named polynomial square forms"] += 1
    return stats


if __name__ == "__main__":
    print("Named degree-four moment identities", compare_named_products(), flush=True)
    print("Fourier signs, literal forbidden corners and full-group spectra", signed_moments(), flush=True)
    print("Affine gates with reused inputs on a satisfying source law", original_circuit_pullback(), flush=True)
