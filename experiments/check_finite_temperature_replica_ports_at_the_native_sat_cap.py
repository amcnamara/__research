"""Check the effective edge, minority counts, noisy physical meter identity and native budget."""

from fractions import Fraction as F
from itertools import product
from math import exp, expm1, log, log1p

from rounding_noisy_conditionals_on_cold_sat_row_bases import COLD, ERROR
from synthesizing_pauli_clause_updates import parity


def equality_table():
    tables = []
    for target in (0, 1):
        table = {}
        for u, v in product(range(2), repeat=2):
            table[u, v] = (1 << 58) * sum(
                COLD ** ((u ^ dummy ^ target) + (v ^ dummy ^ target)) for dummy in (0, 1)
            )
        assert table[0, 0] == table[1, 1] == (1 << 58) * (1 + COLD**2)
        assert table[0, 1] == table[1, 0] == (1 << 59) * COLD
        tables.append(table)
    assert tables[0] == tables[1]
    return tables[0][0, 1] / tables[0][0, 0]


def minority_control(degree):
    tested = 0
    for left, right in product(range(degree+1), repeat=2):
        smaller = min(left+right, 2*degree-left-right)
        cut = left*(degree-right) + right*(degree-left)
        assert cut >= F(degree, 2)*smaller
        tested += 1
    return tested


def physical_channel():
    """Enumerate every replica configuration and every prefix on a two-cluster example."""
    clusters = ((0, 1, 2), (3, 4, 5))
    edges = [(g[i], g[(i+1) % 3]) for g in clusters for i in range(3)]
    rows = ((0b001001, 0), (0b010010, 1))
    meters = (0b001100, 0b100001)
    lam = equality_table()
    tau = COLD**24 / (1+COLD**24)
    masses = {}
    for word in range(64):
        cut = sum((word >> i ^ word >> j) & 1 for i, j in edges)
        logical = [int(sum((word >> i) & 1 for i in g) >= 2) for g in clusters]
        consensus = sum(logical[j] << i for j, g in enumerate(clusters) for i in g)
        defects = word ^ consensus
        actual = sum(parity(mask & word) ^ sign for mask, sign in rows)
        baseline = sum(parity(mask & consensus) ^ sign for mask, sign in rows)
        assert actual >= baseline-defects.bit_count()
        assert sum(parity(defects & mask) for mask in meters) <= defects.bit_count()
        masses[word] = lam**cut * COLD**actual
    base = sum(masses.values())
    readings = 0
    for gauge in (0, 13, 62):
        shifted = {word ^ gauge: mass for word, mass in masses.items()}
        for length in (0, 1):
            for prefix in product(range(2), repeat=length):
                targets = [bit ^ parity(meters[i] & gauge) for i, bit in enumerate(prefix)]
                posterior = {word: mass * COLD**(24*sum(
                    parity(word & mask) ^ target for mask, target in zip(meters, targets)))
                    for word, mass in shifted.items()}
                mask = meters[length]
                read = sum(v for word, v in posterior.items() if parity(word & mask)) / sum(posterior.values())
                p = 1-read if parity(mask & gauge) else read
                for next_bit in (0, 1):
                    def probability(labels):
                        return sum(mass * tau**h * (1-tau)**(len(labels)-h)
                                   for word, mass in masses.items()
                                   for h in [sum(parity(word & m)^b for m, b in zip(meters, labels))]) / base
                    q = tau + (1-2*tau)*p
                    assert probability(prefix+(next_bit,))/probability(prefix) == (q if next_bit else 1-q)
                    readings += 1
    return readings


def native_budget():
    exponent = -log(2) - 1.04 * (log(.51 + .49*float(COLD)) + (.0001 + .0000005)*log(256))
    lam = equality_table()
    zeta = 30*log(1/float(lam)) - log(256) - 122
    noise = log1p(expm1(122)/(1+256**24))
    clipping = -log(1-2*float(ERROR))
    defects = 220 * log1p(exp(-zeta))
    margin = exponent - noise - clipping - defects
    assert lam == F(512,65537) and margin > .000234
    assert 80+48 == 128 and 80+24 == 104
    return exponent, noise, defects, clipping, margin


if __name__ == "__main__":
    print("Relative penalty, complete bipartite shores, exact channel branches",
          equality_table(), minority_control(80), physical_channel())
    print("Original exponent, noise, replica, rounding and remaining margin", native_budget())
