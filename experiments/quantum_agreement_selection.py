"""Exact raw-clause and rational readout controls, plus small orbit tests."""

from fractions import Fraction
from itertools import product
from math import gcd, pi, sin


def block_report(word, offset):
    a = word & 1
    r, u, v, y = [(word >> (offset+i)) & 1 for i in range(4)]
    pins = [int((r, u, v) == (0, x, z)) for x, z in product(range(2), repeat=2)]
    return pins + [int((r, y, a) == (1, 1, 0)), int((r, y, a) == (1, 0, 1))]


def matrix_step(amp, site, mat):
    output = amp.copy()
    for x in range(len(amp)):
        if (x >> site) & 1:
            continue
        y = x | (1 << site)
        output[x] = mat[0][0]*amp[x] + mat[0][1]*amp[y]
        output[y] = mat[1][0]*amp[x] + mat[1][1]*amp[y]
    return output


def norm2(z):
    return int(z.real)**2 + int(z.imag)**2


def check_bases():
    # The listed integer matrices are unitary after division by their denominator.
    bases = [(((3, 4), (-4, 3)), 5), (((4, -3), (3, 4)), 5),
             (((3, 4j), (4j, 3)), 5), (((1, 1), (1, -1)), 0)]
    # The last denominator is sqrt(2); track its square without irrational arithmetic.
    dsq = [d*d if d else 2 for _, d in bases]
    ns = 9
    reports = []
    for word in range(1 << ns):
        bits = block_report(word, 1) + block_report(word, 5)
        reports.append(sum(v << j for j, v in enumerate(bits)))
    for site in (1, 5):
        for w in range(1 << ns):
            if not ((w >> site) & 1):
                assert reports[w] == reports[w ^ (1 << (site+3))]
    controls = 0
    for l in range(4):
        amp = [(1, 1j, -1, -1j)[(v + v.bit_count()) % 4]
               if l < 2 or (v % (l+2)) else 0 for v in reports]
        retain = sum(norm2(z) for z in amp)
        plan = [(2*l+1) % 4, l, (l+1) % 4, (l+2) % 4, (3-l) % 4]
        rotated_sites = [0, 1, 4, 5, 8]
        den = 1 << ns
        for site, choice in zip(rotated_sites, plan):
            amp = matrix_step(amp, site, bases[choice][0])
            den *= dsq[choice]
        assert Fraction(sum(norm2(z) for z in amp), den) == Fraction(retain, 1 << ns)
        for subset in (1, 2, 3):
            for desired in product(range(2), repeat=subset.bit_count()):
                chosen = [(1+4*j, plan[2+2*j]) for j in range(2) if subset & (1 << j)]
                bound = Fraction(1)
                for (_, basis), b in zip(chosen, desired):
                    row = bases[basis][0][b]
                    p = Fraction(norm2(sum(row)), 2*dsq[basis])
                    bound *= (1+p)/2
                mass = sum(norm2(z) for w, z in enumerate(amp)
                           if all(w & (1 << site) and ((w >> (site+3)) & 1) == b
                                  for (site, _), b in zip(chosen, desired)))
                assert Fraction(mass, den) <= bound
                controls += 1
    # The numerical constant used after summing over all old words.
    assert (1 << 57) * 9**400 < 10**400
    return len(reports), controls


def check_packets():
    count = 0
    for f in range(16):
        forbidden = [(a, b, 1-((f >> (2*a+b)) & 1)) for a, b in product(range(2), repeat=2)]
        for a, b, z in product(range(2), repeat=3):
            # Factor 2 clears the two Hadamard normalizers in Z H D H Z.
            out = [0, 0]
            for j, k in product(range(2), repeat=2):
                phase = -1 if (a, b, j) in forbidden and j == 0 else 1
                out[k] += (-1)**(z + z*j + j*k + k) * phase
            target = z ^ ((f >> (2*a+b)) & 1)
            assert out[target] == 2 and out[1-target] == 0
            count += 1
    return count


class PowerPackets:
    """Three-bit permutation powers built with actual two-input proper gate packets."""

    def __init__(self, cycle, width):
        self.gates = []
        self.width = width
        # Inputs 0..width-1, followed by two distinct initially zero wires and a one wire.
        zero, idle, one = width, width+1, width+2
        state = [one if (cycle[0] >> j) & 1 else zero for j in range(3)]
        self.base = width+3

        def gate(a, b, truth):
            assert a != b
            label = self.base + len(self.gates)
            self.gates.append((a, b, truth))
            return label

        for exponent_bit in range(width):
            power = list(range(8))
            for i, arg in enumerate(cycle):
                power[arg] = cycle[(i+(1 << exponent_bit)) % len(cycle)]
            shifted = []
            # A sum of atom indicators describes each output of this permutation.
            for j in range(3):
                acc = zero
                for arg in range(8):
                    if not ((power[arg] >> j) & 1):
                        continue
                    atom = one
                    for k in range(3):
                        bit = state[k]
                        # Fresh copy makes all packet sites distinct, including startup constants.
                        port = gate(bit, idle, 12)  # truth(a,b)=a
                        truth = 8 if ((arg >> k) & 1) else 4
                        atom = gate(atom, port, truth)
                    acc = gate(acc, atom, 6)
                delta = gate(acc, state[j], 6)
                active = gate(exponent_bit, delta, 8)
                shifted.append(gate(active, state[j], 6))
            state = shifted
        self.outputs = state

    def evaluate(self, exponent, check=False):
        bits = [(exponent >> j) & 1 for j in range(self.width)] + [0, 0, 1]
        for a, b, truth in self.gates:
            row = 2*bits[a]+bits[b]
            value = (truth >> row) & 1
            if check:
                # On the honest physical trace every packet passes; toggling its output
                # violates uniquely the printed corner indexed by the current parents.
                failures = [int(row == z and value != ((truth >> z) & 1)) for z in range(4)]
                flipped = [int(row == z and (1-value) != ((truth >> z) & 1)) for z in range(4)]
                assert sum(failures) == 0 and sum(flipped) == 1
            bits.append(value)
        return sum(bits[p] << j for j, p in enumerate(self.outputs))


def combine(a, m, b, n):
    g = gcd(m, n)
    if (a-b) % g:
        return None
    step = n//g
    k = 0 if step == 1 else ((b-a)//g * pow(m//g, -1, step)) % step
    return (a+m*k) % (m*step), m*step


def check_orbits():
    cycles = [(3, 6, 1, 5, 2), (4, 0, 3, 7, 1, 2), (2, 0, 7, 3, 6, 1, 4)]
    recovered, spectra, gates = [], 0, 0
    power_maps = []
    width, q = 8, 256
    for cycle in cycles:
        circuit = PowerPackets(cycle, width)
        power_maps.append(circuit)
        outputs = [circuit.evaluate(k) for k in range(q)]
        assert outputs == [cycle[k % len(cycle)] for k in range(q)]
        r = len(cycle)
        candidates = set()
        for h in range(r):
            k = (2*q*h+r)//(2*r)
            delta = Fraction(h, r)-Fraction(k, q)
            prob = 1.0 if delta == 0 else (sin(pi*q*float(delta))/(q*sin(pi*float(delta))))**2
            assert prob >= 4/pi**2 - 1e-10
            candidate = Fraction(k, q).limit_denominator(8).denominator
            if gcd(h, r) == 1:
                assert candidate == r
            if outputs[candidate] == cycle[0]:
                candidates.add(candidate)
            spectra += 1
        assert min(candidates) == r
        recovered.append(r)
        gates += len(circuit.gates)
    coeffs = [2, 4, 3]
    offsets = [(-c*37) % r for c, r in zip(coeffs, recovered)]
    merged = (0, 1)
    for r, c, offset in zip(recovered, coeffs, offsets):
        g = gcd(r, c)
        assert offset % g == 0
        modulus = r//g
        residue = (-offset//g * pow(c//g, -1, modulus)) % modulus
        merged = combine(*merged, residue, modulus)
    assert merged == (37, 105)
    honest = []
    for t in range(1, 61):
        costs = [circuit.evaluate(c*t+offset, check=(t == 37)) != cycle[0]
                 for circuit, cycle, c, offset in zip(power_maps, cycles, coeffs, offsets)]
        if not any(costs):
            honest.append(t)
    assert honest == [37]
    tests = 0
    for m, n in product(range(1, 10), repeat=2):
        for a, b in product(range(m), range(n)):
            expected = [k for k in range(m*n//gcd(m, n)) if k % m == a and k % n == b]
            merged = combine(a, m, b, n)
            assert expected == ([] if merged is None else [merged[0]])
            tests += 1
    return gates, spectra, recovered, honest, tests


if __name__ == "__main__":
    print("two guarded blocks, input words and exact product-readout bounds", check_bases())
    print("phase-correct native packet basis actions", check_packets())
    print("printed gates, spectral peaks, recovered periods, joint old words, CRT checks",
          check_orbits())
