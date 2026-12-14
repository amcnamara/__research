"""Check the stopped-query comparison on every two-bit Boolean verifier.

The two address calls surround the verifier and a binary Walsh transform.
The no-verifier run uses exactly the same address. Its proof of success
for a stopped read uses ordinary addresses, never a conditioned address.
"""
from fractions import Fraction as F
from itertools import product

from check_single_phase_chain_readout import evaluations, moments, transform


def scores(address_bits, marked, layers):
    signs = [1 - 2 * (address_bits >> j & 1) for j in range(4)]
    # Start in |++>. Insert a verifier sign at each of the middle layers.
    vec = [F(z, 2) for z in signs]
    dummy = list(vec)
    found = 0
    for _ in range(layers):
        found += sum(dummy[i] ** 2 for i in range(4) if marked >> i & 1)
        vec = [a * (1 - 2 * (marked >> i & 1)) for i, a in enumerate(vec)]
        vec = [x / 2 for x in transform(vec)]
        dummy = [x / 2 for x in transform(dummy)]
    assert sum(x*x for x in vec) == sum(x*x for x in dummy) == 1

    def echo(state):
        return (sum(x*y for x, y in zip(signs, state)) / 2) ** 2

    return echo(vec), echo(dummy), F(found, layers)


def test():
    cases = 0
    for q, poly in ((4, 7), (64, 67), (1024, 1033)):
        mu = moments(q, evaluations(q, poly))
        dist = [w / 16 for w in transform([mu[j] for j in range(16)])]
        assert min(dist) >= 0 and sum(dist) == 1
        best = (F(-1),)
        for layers, marked in product((1, 2, 3, 4), range(16)):
            trials = [scores(bits, marked, layers) for bits in range(16)]
            hits = sum(p * row[2] for p, row in zip(dist, trials))
            if not marked:
                assert hits == 0 and all(x == y for x, y, _ in trials)
            for i in range(4):
                if not marked >> i & 1:
                    continue
                mass = sum(p for bits, p in enumerate(dist) if bits >> i & 1)
                assert mass > 0

                def gap(col):
                    return sum(p * row[col] * (F(bits >> i & 1, 1) / mass - 1)
                               for bits, (p, row) in enumerate(zip(dist, trials)))

                real, dummy = gap(0), gap(1)
                # The signed difference gives the stronger comparison.
                assert (real - dummy) ** 2 * mass <= 4 * layers**2 * hits * (1 - mass)
                cases += 1
                best = max(best, (abs(real) - abs(dummy), layers, marked, i, hits))
        gain, layers, marked, i, hits = best
        assert gain > 0
        print(f"q={q} max absolute-gap gain={float(gain):.9f} layers={layers} "
              f"verifier={marked:04b} target={i} ordinary hit={float(hits):.9f}")
    assert cases == 384
    print("checked", cases, "target comparisons and 12 empty verifiers")


if __name__ == "__main__":
    test()
