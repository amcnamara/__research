"""Checks for the passive starting word on a signed bipartite expander."""

from collections import deque
from fractions import Fraction as F
from itertools import product
from math import isqrt

from clamped_raw_word_gap import gate_sum, gate_violations
from interior_selector_marginal import IDENTITY, bridge, mul, private
from physical_cycle_wall_locations import packet
from sampler_local_views import mgg_edges


def regular_double(side):
    half = side**2
    degrees = [0] * half
    edges = []
    for u, v in mgg_edges(side):
        degrees[u] += 1
        degrees[v] += 1
        edges.extend(((u, half+v), (v, half+u)))
    # Restore all omitted loop incidences, then add the identity matching.
    for i, degree in enumerate(degrees):
        edges.extend([(i, half+i)] * (9-degree))
    return 2*half, edges


def graph_checks(side):
    n, edges = regular_double(side)
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(neighbors) == 9 for neighbors in adj)
    gauge = {0: 0}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in gauge:
                gauge[v] = 1 ^ gauge[u]
                queue.append(v)
            assert gauge[v] == 1 ^ gauge[u]
    assert len(gauge) == n and sum(gauge.values()) == n // 2
    minimum = [len(edges)]*(n+1)
    # Update the violation count along a Gray ordering of every raw word.
    last = 0
    failures = len(edges)
    for index in range(1 << n):
        word = index ^ (index >> 1)
        if index:
            bit = (word ^ last).bit_length()-1
            old = (last >> bit) & 1
            equal_before = sum(((last >> v) & 1) == old for v in adj[bit])
            failures += 9 - 2*equal_before
        if index % 251 == 0:
            assert failures == sum(((word >> u) & 1) == ((word >> v) & 1) for u, v in edges)
        weight = word.bit_count()
        minimum[weight] = min(minimum[weight], failures)
        last = word
    assert minimum == [9*abs(n//2-j) for j in range(n+1)]
    return 1 << n


def matrix_product(matrices):
    result = IDENTITY
    for matrix in matrices:
        result = mul(result, matrix)
    return result


def tiny_ring():
    # One signed-inequality edge with four pin/clause selectors, four
    # rewards and two private gates. Both chart weights retain a ternary
    # probe and a shifted spacer. Here a=J=K=1 is a finite arithmetic check.
    ordinary = [mul(private(c), bridge(1)) for c in range(2)]
    probe = [mul(private(c, probe=True), bridge(1, demand=1)) for c in range(2)]
    selector_edges = mgg_edges(2)
    phases = [[0, 0] for _ in range(4)]
    terms = 0
    for selectors in product(range(2), repeat=4):
        phase = int(sum(selectors) > 2)
        t0, t1, tc, td = selectors
        equality_controls = []
        for i, j in selector_edges:
            equality_controls.extend((int(not selectors[i] or selectors[j]),
                                      int(not selectors[j] or selectors[i])))
        last = matrix_product([ordinary[c] for c in equality_controls] + [probe[t0]])
        for x in range(4):
            left, right = x & 1, x >> 1
            prefix = matrix_product([ordinary[int(t0 or not left)], ordinary[int(t1 or not right)]])
            for g, h in product(range(2), repeat=2):
                gates = packet(tc, g, left, right) + packet(td, h, 1-left, 1-right)
                before_rewards = mul(prefix, matrix_product(ordinary[c] for c in gates))
                for y in product(range(2), repeat=4):
                    rewards = [ordinary[int(t or not bit)] for t, bit in zip(selectors, y)]
                    out = mul(mul(before_rewards, matrix_product(rewards)), last)
                    phases[x][phase] += sum(out[i][i] for i in range(3))
                    terms += 1
    return phases, terms


def race_and_stationarity(phases):
    raw = [sum(row) for row in phases]
    total = sum(raw)
    pi = [F(w,total) for w in raw]
    # Distinct chart envelopes test restarting the raw-word choice as well as
    # its internal chart after a rejection.
    bounds = [[F(5*a,4), F(3*b,2)] for a,b in phases]
    b = [sum(row) for row in bounds]
    kernels = []
    for flip in (1, 2):
        rows = []
        for x in range(4):
            choices = (x, x ^ flip)
            trial = {}
            for z in choices:
                selection = b[z] / sum(b[j] for j in choices)
                accepted = sum(bounds[z][i]/b[z] * phases[z][i]/(2*bounds[z][i]) for i in (0,1))
                trial[z] = selection * accepted
            success = sum(trial.values())
            assert success >= F(1,3)
            row = [trial.get(z,0)/success for z in range(4)]
            assert all(row[z] == F(raw[z],sum(raw[j] for j in choices)) for z in choices)
            rows.append(row)
        assert all(pi[x]*rows[x][z] == pi[z]*rows[z][x] for x,z in product(range(4),repeat=2))
        kernels.append(rows)
    current = [F(1),F(0),F(0),F(0)]
    for step in range(12):
        rows = kernels[step % 2]
        current = [sum(current[x]*rows[x][z] for x in range(4)) for z in range(4)]
        assert sum(current) == 1 and all(v <= p/pi[0] for v,p in zip(current,pi))
    return F(raw[1], raw[0] + raw[1])


def constants():
    lam = F(1,2**96)
    inflation = F(101,100)**2*(1+lam)**2
    assert inflation**16 < 2
    cases = 0
    for side in range(8,129,4):
        n = 2*side**2
        selectors = (isqrt(10*n-1)+1)**2
        assert selectors <= 11*n
        assert n // 32 + 7*n // 16 == 15*n // 32
        # Exponents in sixteenths and thirty-seconds respectively.
        assert 16*n + 11*n - 48*n == -21*n
        assert 32*n + 22*n + 32*11*n - 95*9*n == -449*n
        cases += 1
    for literals, selector in product(product((0,1), repeat=3), (0,1)):
        for penalty in (F(1,8),F(1,256)):
            z=sum(penalty**gate_violations(selector,literals,g) for g in (0,1))
            assert z==gate_sum(selector,literals,penalty)
            assert z <= 1+penalty
            if selector and not any(literals):
                assert z==2*penalty
    return cases


if __name__ == "__main__":
    words = graph_checks(2) + graph_checks(3)
    phases, terms = tiny_ring()
    probability = race_and_stationarity(phases)
    cases = constants()
    print(f"Verified exact radial minimum loss on {words:,} signed-expander words.")
    print(f"Summed {terms:,} Boolean configurations with literal ternary transfers.")
    print(f"Both exact two-word Gibbs kernels and 12 inhomogeneous stationarity tests passed.")
    print(f"Weak two-site ring gauge probability in its orbit: {float(probability):.10f}.")
    print(f"Certified the shell exponent constants at {cases} square sizes.")
