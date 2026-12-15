"""Equal-symbol positions, hidden phases and the cutoff-rate test."""
from fractions import Fraction
from itertools import product
from math import log, sqrt

import numpy as np

from addressing_two_signed_arms_of_the_tripartite_shift import Shift
from charging_active_queries_in_a_tilted_late_response import entropy_cost
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot
from paired_overlaps_in_a_coded_late_answer import (
    categorical, check_gram, cutoff, mass,
)


def physical():
    host = Shift(2, 12, (0,)*7+(1,), 2)
    on = [(u, u) for u in range(4)]
    off = [(u, u ^ v) for u in range(4) for v in (1, 2)]
    loc, = [host.n+slot(host.n, c) for c, addr in host.banks.items()
            if addr == (0, 0, 0, 0, 11, 0)]

    def encode(u, v, flip):
        return (tuple(n ^ (2048*flip) for n in (16*u, 2+16*u)),
                tuple(n ^ (2048*flip) for n in (48-16*v, 52-16*v)), (4048, 4043))

    counts = np.zeros((2, 2), dtype=int)
    for (u, v), orientation, bit in product(product(on, off), range(2), range(2)):
        a, b = (u, v) if orientation == 0 else (v, u)
        pair = encode(*a, bit), encode(*b, 0)
        trials = public_rows(host, (pair,)*4, host.history(0))
        assert [j for j, *_ in host.receive(trials, 0)] == [orientation]*2
        for side in trials:
            observed = 1-dict((i, t) for i, t, _ in side[host.mark:]).get(loc, 1)
            assert observed == bit
        counts[orientation, observed] += 1
    assert np.all(counts == 32)
    print("physical", host.n, loc, counts.tolist())


def codes():
    simplex = np.array([(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)])
    for c in (1., 1.7):
        for b in (.8, .96):
            a = check_gram(simplex, b, False, c)
            d = check_gram(simplex, b, True, c)
            assert a[2] == 4 and d[2] == 12
            assert abs(2*a[1]-d[1]) < 1.e-10
            assert abs(d[1]-3*(1-b*b)) < 1.e-10
            assert np.max(abs(d[3]-a[3])) > .004
            print("scale", c, "bias", b, "constant", a[:3], "fair", d[:3])
    print("categorical ranks", [categorical(simplex, np.array([[p, 1-p], [1-p, p]]))
                                for p in (.5, .8, 1.)])
    # Average over all sequences of nonzero columns and test the
    # Walsh converse on each code, even when two messages collide.
    z = Fraction(3, 5)
    n = 0
    for k in range(1, 7):
        costs = []
        for rows in product((1, 2, 3), repeat=k):
            code = [[(m & r).bit_count() % 2 for r in rows] for m in range(4)]
            w = mass(code, z)
            assert w >= 4*((1+z)/2)**k-1
            costs.append(w)
        assert sum(costs)/len(costs) == 3*((1+2*z)/3)**k
        n += len(costs)
    print("linear arrays", n)
    for b in (1., .8, .5, 1.e-8):
        print("rates", b, cutoff(b), entropy_cost(b))
        assert b*b/(4*log(2)) <= cutoff(b)+1.e-15
    assert sqrt(1-.8**2) < .61


if __name__ == "__main__":
    physical()
    codes()
