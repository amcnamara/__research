"""Exact controls for the two sparse simulations and the output-law lower bounds."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from random import Random

from sparse_oracle_state_and_probability_proxies import (
    FiniteCircuit, apply_oracle, grover_overlap, mass_at_addresses, rotation_layer, sparse_proxy,
)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def norm2(vector):
    return dot(vector, vector)


def finite_circuits(stats):
    rng = Random(4491)
    angles = [(F(3, 5), F(4, 5)), (F(-5, 13), F(12, 13)), (F(0), F(1)), (F(1), F(0))]
    for n, q, phase in product((2, 4, 8), range(1, 5), (False, True)):
        layers = []
        for _ in range(q+1):
            order = rng.sample(range(2*n), 2*n)
            layers.append([(order[i], order[i+1], *rng.choice(angles)) for i in range(0, 2*n, 2)])
        outcomes = [i % min(n, 3) for i in range(2*n)]
        circuit = FiniteCircuit(n, layers, outcomes, phase)
        for trial in range(6):
            true = {i for i in range(n) if rng.randrange(3)==0}
            known = {i for i in true if rng.randrange(2)}
            diff = true-known
            fwd, v = circuit.forward(known)
            actual, u = circuit.forward(true)
            assert norm2(v)==norm2(u)==1
            delta = [x-y for x, y in zip(u, v)]
            weights, adjoints = circuit.reference_weights(known, True)
            a = sum(weights[i] for i in diff)
            b = sum(adjoints[i] for i in diff)
            assert sum(weights) == sum(adjoints) == q
            assert norm2(delta) <= 4*q*a
            for r, s in zip(fwd, actual):
                assert sum((x-y)**2 for x, y in zip(r, s)) <= 4*q*a
                stats["exact intermediate state hybrids"] += 1
            laws = list(zip(circuit.distribution(u), circuit.distribution(v)))
            assert sum((x-y)**2 for x, y in laws) <= ((2+8*q)*(a+b))**2

            # Independently form each adjoint component by forward suffix propagation of basis vectors.
            if trial == 0:
                direct = [F(0)]*n
                for tag in set(outcomes):
                    goal = [z if mark == tag else F(0) for z, mark in zip(v, outcomes)]
                    b_tag = F(0)
                    for j in range(q):
                        back = []
                        for i in range(2*n):
                            basis = [F(k == i) for k in range(2*n)]
                            for h in range(j+1, q+1):
                                basis = rotation_layer(basis, layers[h])
                                if h < q:
                                    basis = apply_oracle(basis, known, phase)
                            back.append(dot(basis, goal))
                        address_mass = mass_at_addresses(back)
                        direct = [x+y for x, y in zip(direct, address_mass)]
                        b_tag += sum(address_mass[i] for i in diff)
                        stats["adjoint components by independent forward suffix matrices"] += len(back)
                    assert dot(goal, delta)**2 <= (2+4*q)**2*a*b_tag
                assert direct == adjoints

            for observable in (False, True):
                def ranking(ref):
                    left, right = circuit.reference_weights(ref, observable)
                    return [x+y for x, y in zip(left, right)]
                found, calls, restarts = sparse_proxy(n, q, len(true), F(1, 3), observable, ranking, true.__contains__)
                _, result = circuit.forward(found)
                err = sum((x-y)**2 for x, y in zip(
                    circuit.distribution(result) if observable else result,
                    circuit.distribution(u) if observable else u))
                assert err <= F(1, 9) and found <= true and calls <= n
                stats["complete sparse state or output-law simulations"] += 1


def restart_controls(stats):
    for n in range(1, 11):
        weights = [F((n-i)**2, 3*n) for i in range(n)]
        for mask in range(1<<n):
            for multiple in range(1, 7):
                count = 0
                for k in range(1, n+1):
                    count += mask>>(k-1) & 1
                    if multiple*count >= k:
                        break
                else:
                    mass = sum(x for i, x in enumerate(weights) if mask>>i & 1)
                    assert multiple*mass <= sum(weights)
                    stats["dilute finite prefixes with certified weighted mass"] += 1
    rng = Random(113)
    n = 4096
    for observable in (False, True):
        for marks in ({0, 1, n-1}, {0, n-1}, {76, 211, 308}, {2000, 3000}, {n-1}, set()):
            found, calls, restarts = sparse_proxy(n, 1, len(marks), F(1, 4), observable,
                                                   lambda _: [1]*n, marks.__contains__)
            multiplier = 80 if observable else 64
            assert calls <= 2*multiplier*len(marks)
            assert all(k <= multiplier*h for k, h in restarts)
            assert 4*F(len(marks-found), n) <= F(1, 16)
            if marks == {0, 1, n-1}:
                assert len(restarts)==2 and found == {0, 1}
            # A pass can see a one too late to restart and still return its initial reference.
            if observable and marks == {76, 211, 308}:
                assert found == {76}
            stats["large scans with explicitly checked sparse residual"] += 1
    for _ in range(100):
        weights = sorted((rng.randrange(2000) for _ in range(100)), reverse=True)
        s = rng.randrange(1, 10)
        marks = set(rng.sample(range(100), s))
        proxy, calls, restart = sparse_proxy(100, 1, s, F(1), False, lambda _: weights, marks.__contains__)
        assert calls <= 8*s and 4*sum(weights[i] for i in marks-proxy) <= sum(weights)
        stats["amortized restart and omitted-mass inequalities"] += 1


def grover_prices(stats):
    for s, q, exponent in product((1, 2, 3, 7, 17), (1, 2, 3, 6, 13), (7, 8, 10, 16)):
        eps = F(1, 1<<exponent)
        for power, scale in ((2, 4), (1, 4), (2, 64)):
            cap = int(s*q*q/(scale*eps**power))
            n = 1 << (cap.bit_length()-1)
            overlap = grover_overlap(s, n, q)
            trace_squared = 1-overlap**2
            if power == 1:
                assert trace_squared > 2*eps
            elif scale == 4:
                assert trace_squared > (2*eps)**2
            else:
                assert 2*(1-overlap) > 48*eps**2
            assert n-s+1 >= n//2
            stats["exact Grover polynomial lower-bound endpoints"] += 1
    for s, q, eta, rho in product((1, 4, 11), (1, 3, 12), (F(1, 8), F(1, 64), F(1, 1<<24)), (F(1, 8), F(1, 32))):
        cap = int(s*q*q/(4*eta*rho))
        n = 1 << (cap.bit_length()-1)
        marked = eta+(1-eta)*(1-grover_overlap(s, n, q)**2)
        assert marked*(1-rho) > eta*(1+rho)
        stats["disjoint relative intervals with a uniform probability floor"] += 1


def signs_and_measurement(stats):
    rng = Random(3323)
    for length in (2, 3, 4, 6):
        n = 1 << length
        monomials = [x for x in range(n) if x.bit_count()<=3]
        rows = [sum(1<<j for j, mon in enumerate(monomials) if x & mon == mon) for x in range(n)]
        subsets = combinations(range(n), 4) if length <= 4 else (rng.sample(range(n), 4) for _ in range(2000))
        for subset in subsets:
            space = {0}
            for i in subset:
                space |= {y ^ rows[i] for y in space}
            assert len(space) == 16
            stats["four-address independent polynomial sign evaluations"] += 1
    for n in (2, 4, 8):
        for _ in range(5):
            def vector():
                state = [F(i==0) for i in range(n)]
                for k in range(4):
                    i, j = rng.sample(range(n), 2)
                    state = rotation_layer(state, [(i, j, F(3, 5), F(4, 5))])
                return state
            u, v = vector(), vector()
            distance = F(0)
            for signs in product((-1, 1), repeat=n):
                total_u = F(0)
                for j in range(n):
                    row = [signs[i]*(-1)**((i & j).bit_count()) for i in range(n)]
                    left, right = dot(row, u), dot(row, v)
                    for control in (-1, 1):
                        p = (1+control*left)**2/(4*n)
                        r = (1+control*right)**2/(4*n)
                        distance += abs(p-r)/(2*(1<<n))
                        total_u += p
                        stats["literal sign-interference measurement probabilities"] += 1
                assert total_u == 1
            assert 12*distance**2 >= sum((x-y)**2 for x, y in zip(u, v))


def main():
    stats = Counter()
    finite_circuits(stats)
    restart_controls(stats)
    grover_prices(stats)
    signs_and_measurement(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
