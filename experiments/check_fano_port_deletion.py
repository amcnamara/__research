"""Compare port deletion odds, native partition estimates and rejection to exact masses."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_cubic_fano_port_marginal import pinned_graph
from cubic_fano_port_marginal import CubicPortLaw
from counting_cubic_fano_port_words import PortDeletion


def check_instance(n, edges, matching, t, rng):
    rows, fixed, pins = pinned_graph(n, edges, matching, [rng.choice((-1, 1)) for _ in edges])
    law = CubicPortLaw(rows, fixed, pins, t)
    base = PortDeletion(law)
    ports = law.ports
    weights = {x: law.weight(dict(zip(ports, x))) for x in product(range(2), repeat=n)}
    normalizer = sum(weights.values())
    prefixes = 0
    for length in range(n):
        for prefix in product(range(2), repeat=length):
            fields = dict(base.initial)
            for v, b in zip(ports, prefix):
                base.pin(v, b, fields)
            left = sum(w for x, w in weights.items() if x[:length+1] == prefix+(0,))
            right = sum(w for x, w in weights.items() if x[:length+1] == prefix+(1,))
            assert base.conditional_odds(ports[length], fields, n-length) == right/left
            prefixes += 1
    eps = F(1, 8)
    depth = base.depth(F(1, 8))
    estimates = {}
    nonexact = 0
    for x, mass in weights.items():
        _, q = base.word_probability(depth, word=dict(zip(ports, x)))
        estimates[x] = q
        ratio = q*normalizer/mass
        assert F(7, 8) <= ratio <= F(8, 7)
        nonexact += (ratio != 1)
    assert sum(estimates.values()) == 1
    zhat = base.partition(eps)
    assert 1-eps <= zhat/normalizer <= 1+eps
    zero = (0,)*n
    envelope = 2*weights[zero]/estimates[zero]
    for x, q in estimates.items():
        assert 0 < weights[x]/(envelope*q) <= 1
    assert normalizer/envelope > F(2, 5)
    for _ in range(2):
        word = base.sample(rng)
        assert (fixed | pins).items() <= word.items()
        assert word.keys() == {abs(v) for row in rows for v in row}
    return prefixes, len(weights), nonexact, int(depth < n)


if __name__ == "__main__":
    rng = Random(18014)
    totals = [0]*4
    for n, edges, matching in ((4, list(combinations(range(4), 2)), [(0, 2), (1, 3)]),
                               (8, [(i, i ^ (1 << j)) for i in range(8) for j in range(3)
                                    if not i & (1 << j)], [(i, i+1) for i in range(0, 8, 2)])):
        for t in (F(1, 32), F(1, 8), F(3, 4)):
            result = check_instance(n, edges, matching, t, rng)
            totals = [a+b for a,b in zip(totals, result)]
    assert all(totals)
    print("Exact prefix odds, certified atoms, nonexact atom scores, shortened depths:", *totals)
