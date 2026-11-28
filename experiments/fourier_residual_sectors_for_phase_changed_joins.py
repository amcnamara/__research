"""Independent finite checks for conditional Fourier laws on a native comparison bank."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, log, sqrt


def sign(x):
    return (-1) ** (x.bit_count() % 2)


def native_code(rows, sites):
    """Index the comparison code by site words with the last site pinned to zero."""
    def apply(word):
        bits = [word >> i & 1 for i in range(sites)]
        result = 0
        for i, (a, b, c) in enumerate(rows):
            result |= ((bits[a] ^ bits[b]) | ((bits[a] ^ bits[c]) << 1)) << (2*i)
        return result
    words = [apply(x) for x in range(1 << (sites-1))]
    assert len(set(words)) == len(words)
    return words


def occupancy_moments(code, m, histogram):
    """Count translated subsets of the code by a product over forbidden labels."""
    for size in range(7):
        total = 0
        for subset in combinations(code, size):
            count = 1
            for i in range(m):
                distinct = {(c >> (2*i)) & 3 for c in subset}
                count *= 4-len(distinct)
                if count == 0:
                    break
            total += count
        assert total == len(code) * sum(freq * comb(n, size) for n, freq in histogram.items()
                                        if n >= size)


def gadget():
    rows = [row for row in combinations(range(5), 3) if row != (0, 1, 2)]
    code = native_code(rows, 5)
    inverse = {c: j for j, c in enumerate(code)}
    forest = {(0, 1, 3): (0, 1), (0, 2, 3): (0, 2),
              (0, 1, 4): (0, 4), (1, 2, 3): (1, 3)}
    phases = []
    for row in rows:
        edge = forest.get(row, row[:2])
        x = next(v for v in row if v not in edge)
        phases.append(int(x == row[0]) ^ int(x == row[1]) |
                      ((int(x == row[0]) ^ int(x == row[2])) << 1))

    sectors = defaultdict(list)
    for allowed in product((1, 2, 3), repeat=len(rows)):
        z = sum(x << (2*i) for i, x in enumerate(allowed))
        leader = min(z ^ c for c in code)
        label = inverse[z ^ leader]
        phase = 1j ** sum(x == shifted for x, shifted in zip(allowed, phases))
        sectors[leader].append((label, phase))
    histogram = Counter(map(len, sectors.values()))
    histogram[0] = (4**len(rows))//len(code) - len(sectors)
    assert histogram == {0: 4276, 1: 6095, 2: 4630, 3: 1216, 4: 155, 5: 12}
    occupancy_moments(code, len(rows), histogram)
    total = 0
    marginal = [0] * len(code)
    for amplitudes in sectors.values():
        coefficients = [sum(sign(p & j)*a for j, a in amplitudes) for p in range(len(code))]
        for p, value in enumerate(coefficients):
            marginal[p] += int(value.real)**2 + int(value.imag)**2
        total += sum(map(abs, coefficients))**2
    assert marginal == [3**9]*len(code)
    upper = total/(len(code)**2 * 3**9)
    deficit = 3*histogram[3]/3**9 * (1-sqrt(8/9))/2
    assert 0.83404 < upper < 0.83405 and 1/512 < deficit < 1-upper
    return dict(sorted(histogram.items())), upper, deficit


def direct_circuit():
    rows = [(0, 1, 2), (0, 1, 3)]
    code = native_code(rows, 4)
    dual, = [w for w in range(1, 16) if all(sign(w & c) == 1 for c in code)]
    allowed = [z for z in range(16) if (z & 3) and (z >> 2)]
    truth = {z: 1j**((z & 3) + (z >> 2)) for z in allowed}
    noise = [sum(a * sign(z & e) for z, a in truth.items()) for e in range(16)]
    checks = 0
    for b, nonlinear in product(range(2), repeat=2):
        def decoder(e):
            leader = min(e, e ^ dual)
            return int(e != leader) ^ (nonlinear and leader.bit_count() >= 2)
        quotient = [p for p in range(16) if p < (p ^ dual)]
        limits = []
        for eta in (0, 1):
            magnitudes = []
            for p in quotient:
                cell = sum(sign((b & s) ^ (eta & decoder(p ^ (dual*s)))) *
                           noise[p ^ (dual*s)] for s in (0, 1))
                predicted = 2 * sum(a*sign(z & p) for z, a in truth.items()
                                    if sign(z & dual) == sign(b ^ eta))
                assert abs(cell)**2 == abs(predicted)**2
                magnitudes.append(abs(cell))
                checks += 1
            limits.append(sum(magnitudes)**2)
        completed = [x for x in range(16) if sign(x & dual) == sign(b)]
        born = []
        for x in completed:
            by_residual = [0j, 0j]
            for e in range(16):
                for s in (0, 1):
                    y = e ^ (dual*s)
                    residual = s ^ decoder(y)
                    by_residual[residual] += noise[e] * sign(b & s) * sign(x & y)
            born.append(sum(abs(a)**2 for a in by_residual))
        # Summing over both translated y's multiplies quotient amplitudes by two.
        assert all(v <= 2*sum(limits) + 1.e-8 for v in born)
        assert abs(sum(born) - 2*16*16*len(allowed)) < 1.e-8
    return checks


def global_controls():
    # Take two three-label truth blocks. Their functions may be nonlinear.
    allowed = list(product((1, 2, 3), repeat=2))
    checks = 0
    for k in range(1, 5):
        size = 1 << k
        phases = [(1j)**((q*q + q.bit_count() + (q >> 1)) % 4) for q in range(size)]
        coeffs = [sum(a*sign(q & u) for q, a in enumerate(phases))/size for u in range(size)]
        assert abs(sum(abs(c)**2 for c in coeffs)-1) < 1.e-12
        assert sum(map(abs, coeffs)) <= sqrt(size)+1.e-12
        words, components = [], [[] for _ in coeffs]
        for a, b in allowed:
            qa, qb = ((a*a + 3*a) % size), ((b*b + 1) % size)
            words.append(phases[qa ^ qb])
            signs = [sign(qa & u)*sign(qb & u) for u in range(size)]
            assert abs(sum(c*s for c, s in zip(coeffs, signs))-words[-1]) < 1.e-12
            for terms, local in zip(components, signs):
                terms.append(local)
            checks += 1

        # A fixed projected Fourier readout on all components and the entangled input.
        def projected(amps):
            return sum(abs(sum(z*sign((a | (b << 2)) & mask) for (a, b), z in zip(allowed, amps)))**2
                       for mask in (1, 5, 12))/(16*len(allowed))
        assert projected(words) <= max(map(projected, components))*sum(map(abs, coeffs))**2+1.e-12
    return checks


if __name__ == "__main__":
    histogram, upper, deficit = gadget()
    print("Native allowed-word counts per Fourier residual =", histogram)
    print("Flat-syndrome conditional bound and uniform phase deficit =", upper, deficit)
    print("Direct covariance/Fourier joint-cell checks =", direct_circuit())
    failure = 1/512
    bits = 128 * ((1-failure)*log((1-failure)/(1-deficit)) + failure*log(failure/deficit))/log(2)
    assert 0.25901 < bits < 0.25902
    print("Global-phase factorizations and obstruction bits per source clause =", global_controls(), bits)
