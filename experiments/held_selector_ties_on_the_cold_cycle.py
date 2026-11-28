"""Verify cold selector stars, their two integrated odds and directed microscopic scores."""

from fractions import Fraction as F
from itertools import product
from math import prod

from interior_selector_marginal import A, W, bridge, mul, private
from refreshed_false_native_triples import row_means
from sampler_cut_mixtures import mgg_edges


def cold_stars(side):
    n = side**2//2
    graph = [[] for _ in range(side**2)]
    for u, v in mgg_edges(side):
        graph[u].append(v)
        graph[v].append(u)
    regular = {i for i, ns in enumerate(graph) if i and len(ns) == len(set(ns)) == 8 and i not in ns}
    candidates = [i for i in range(n) if i in regular and set(graph[i]) <= regular]
    for i in candidates:
        chosen = sorted(graph[i])[:4]
        for j, v in enumerate(chosen):
            assert len(set(graph[v]) & set(chosen[:j])) <= 3
        assert len(set(graph[i])-set(chosen)) == 4
    return len(candidates)


def site_odds():
    count = 0
    for degree in (4, 6, 8):
        for neighbors in product(range(2), repeat=degree):
            if 2*sum(neighbors) != degree:
                continue
            for pin, reward in product(range(2), repeat=2):
                def truths(t):
                    rows = [int(t or not pin), int(t or not reward)]
                    for v in neighbors:
                        rows.extend((int(not t or v), int(t or not v)))
                    return rows
                old, new = truths(0), truths(1)
                worsen = sum(o > z for o, z in zip(old, new))
                improve = sum(o < z for o, z in zip(old, new))
                assert worsen == degree//2 and improve == degree//2+pin+reward
                count += 1
    mu0, mu1 = row_means()
    assert (mu0-mu1)/2-F(1, 32*W) > F(1, 2000)
    assert -(mu0+mu1) < F(27, 100)
    assert F(1, 2000)-F(27, 100*4*512) > F(1, 3000)
    minimum = 8*512*338000
    assert F(minimum, 2*6000**2) > 18
    assert F(1, 1)/F(27, 10)**18 + 48000/F(27, 10)**31 < F(1, 10**6)
    assert F(A, A+1)**(minimum//12000) < F(1, 1000)
    return count


def frozen_boundaries():
    checked = 0
    # Four tied neighbors contribute two switches each way; a reward at one
    # supplies the extra repaired false control. The arms have distinct pins.
    controls = (1, 1, 0, 0, 0)
    for k, shift in product((2, 3), range(3)):
        for seed in range(9):
            def mass(cs):
                result = []
                for i, c in enumerate(cs):
                    t = mul(mul(bridge(k), private(c)), bridge(k, (shift+i) % 3))
                    result.append(t[(seed+i) % 3][(seed//3+2*i) % 3])
                return prod(result)
            old, new = mass(controls), mass(tuple(1-c for c in controls))
            rho = F(W**k+2, W**k-1)
            assert 1/rho**10 <= F(new*2559, old*2560) <= rho**10
            checked += 1
    return checked


if __name__ == "__main__":
    sizes = [(side, cold_stars(side)) for side in (12, 24, 48, 96)]
    assert sizes == [(12, 0), (24, 32), (48, 432), (96, 2928)]
    print(f"Regular raw-pin centers at four even selector sides: {sizes}.")
    print(f"{site_odds()} literal tied-star comparisons and {frozen_boundaries()} shifted boundary odds.")
