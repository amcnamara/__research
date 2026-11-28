"""Rational transport and rare-noise checks for edits on the center-side XOR star chain."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, prod

from center_side_star_repairs import bit, conditional_options, parity, targets, translations


BITS = (0, 1)


def square_transport(independent, desired):
    """Minimum l1 edge flow on the square in circular 00, 01, 11, 10 order."""
    flow = []
    running = F(0)
    for a, b in zip(independent, desired):
        running += a-b
        flow.append(running)
    assert running == 0
    median = sorted(flow)[1]
    return sum(abs(f-median) for f in flow)


def scalar_checks():
    count = 0
    for optimum in (F(1, 10), F(1, 5), F(1, 3), F(2, 5)):
        s = 2*optimum+optimum**2
        p = (1-s)/2
        table = ((1-p)/2, p/2, (1-p)/2, p/2)
        exact = (1-optimum)/2
        grid = [F(i, 20) for i in range(21)]+[exact]
        for a, b in product(grid, repeat=2):
            initial = ((1-a)*(1-b), (1-a)*b, a*b, a*(1-b))
            distance = square_transport(initial, table)
            dual = max(abs(a-F(1, 2))+abs(b-F(1, 2)), abs(a+b-2*a*b-p))
            assert distance == dual and distance >= optimum
            if a == b == exact:
                assert distance == optimum
            count += 1
    return count


def bridge_tables():
    count = 0
    for p in (F(1, 5), F(1, 4), F(1, 3), F(2, 5)):
        s = 1-2*p
        triple_error = (1-s**3)/2
        majority_error = (1-(3*s-s**3)/2)/2
        joint = Counter()
        majority = F(0)
        for bits in product(BITS, repeat=9):
            x, y, z, *noise = bits
            w = F(1, 8)*prod(p if e else 1-p for e in noise)
            a, b = x ^ y, y ^ z
            pair = (a ^ noise[0], a ^ noise[1] ^ noise[2])
            other = (b ^ noise[3], b ^ noise[4] ^ noise[5])
            joint[pair, other] += w
            majority += w*(sum(noise[:3]) >= 2)
            count += 1
        assert majority == majority_error
        for u, v in product(product(BITS, repeat=2), repeat=2):
            expected = prod((triple_error if a != b else 1-triple_error)/2 for a, b in (u, v))
            assert joint[u, v] == expected
    return count


def noise_couplings():
    count = 0
    for p in (F(1, 5), F(1, 4), F(1, 3), F(2, 5)):
        keep = (1-2*p)/(1-p)
        for bad in BITS:
            law = {(0, 0): 1-2*p, (0, 1): p, (1, 0): p} if bad else {(0, 0): 1-p, (1, 1): p}
            for side in BITS:
                assert sum(w for e, w in law.items() if e[side]) == p
            for final in BITS:
                joint = sum(w for (a, b), w in law.items() if b == final and bad ^ a ^ b)
                conditional = joint/(p if final else 1-p)
                assert conditional == keep*bad*(1-final)
                count += 1
    return count


def repaired_costs(k, desired):
    """Enumerate the uncapped rational clean transport before adding output noise."""
    selected = targets(k)
    for options in product(*(conditional_options(desired, i) for i in selected)):
        centers, recovered, bridges = 0, desired, 0
        mass = F(1)
        for i, (a, b, prob) in zip(selected, options):
            centers |= a << i
            recovered ^= (bit(desired, i) ^ b) << i
            bridges |= a*(3 << (i-1))
            mass *= prob
        incorrect_outputs = (bridges ^ parity(desired, k)) << (3*k)
        for i in range(k):
            if bit(recovered ^ desired, i):
                incorrect_outputs |= 7 << (3*i)
        yield (centers ^ desired).bit_count(), incorrect_outputs, mass


def gauge_controls():
    count = 0
    for k in (4, 5, 6, 7):
        signal = F(1, 3)
        p = (1-signal)/2
        keep = signal/(1-p)
        # This literal eight-mask clean construction has the same mask-averaged
        # center and output means at every desired center word.
        cmean = omean = F(0)
        for word in range(1 << k):
            for c, bad, pr in repaired_costs(k, word):
                cmean += c*pr/(1 << k)
                omean += bad.bit_count()*pr/(1 << k)
        assert cmean+omean == F(2*k-1, 2)-F(len(targets(k)), 16)
        # (sqrt(2)-1) is irrational; square the equivalent positive inequality.
        assert (1+omean/(k-2))**2 >= 2
        cap = ceil(cmean+keep*omean)
        width = 4*k-1
        for word in range(1 << k):
            for errors in (0, (1 << width)-1, ((1 << width)-1)//3, (word*78541) % (1 << width)):
                expected = success = F(0)
                for mask in translations(k):
                    for c, bad, mass in repaired_costs(k, word ^ mask):
                        usable = (bad & ~errors).bit_count()
                        expected += mass*(c+keep*usable)/8
                        success += mass*sum(comb(usable, j)*keep**j*(1-keep)**(usable-j)
                                            for j in range(min(usable, cap-c)+1))/8
                assert expected <= cmean+keep*omean
                assert success >= F(1, cap+1)
                count += 1
    return count


def count_editor(m, p):
    r = ceil(m*(F(1, 2)-p))
    q = [F(0)]*(m+1)
    for j in range(m+1):
        low, high = max(0, j-r), min(m, j+r)
        w = F(comb(m, j), (1 << m)*(high-low+1))
        for out in range(low, high+1):
            q[out] += w
    target = [comb(m, j)*p**j*(1-p)**(m-j) for j in range(m+1)]
    assert sum(q) == sum(target) == 1
    assert all(a <= (m+1)**2*b for a, b in zip(target, q))
    return r, sum(a*a/b for a, b in zip(target, q))


if __name__ == "__main__":
    square = scalar_checks()
    bridge = bridge_tables()
    coupling = noise_couplings()
    gauges = gauge_controls()
    types = 0
    for m in range(1, 43):
        for p in (F(1, 10), F(1, 4), F(1, 3), F(2, 5), F(9, 20)):
            count_editor(m, p)
            types += m+1
    cap, moment = count_editor(193, F(1, 3))
    print(f"Checked {square:,} optimal square transports, {bridge:,} noisy bridge configurations "
          f"and {coupling} local noise conditionals.")
    print(f"Verified {gauges:,} gauge and error records and {types:,} fair-count output types.")
    print(f"At k=64, p=1/3 the count editor has cap {cap} and moment {float(moment):.8f}.")
