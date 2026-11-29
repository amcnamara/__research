"""Noisy marked parity under arbitrary quadratic sign questions and on both native grids."""

from fractions import Fraction as F
from itertools import combinations, product
from math import log
from random import Random

import networkx as nx

from check_regular_cold_queries_and_long_plane_spin_pairs import hidden_problem, image
from noisy_gauges_and_quadratic_cold_prefix_queries import (
    binary_rank, fwht, noisy_expectations, noisy_trial, parity, principal_rank, quadratic_sign,
)
from planar_cold_responses_on_hidden_sixty_site_stars import PlanePairLaw, pair, planar_omitted_probability


def polar_matrix(n, mask):
    rows = [0]*n
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        if mask >> k & 1:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return rows


def constants():
    values = []
    for den in (1025, 2049):
        q = 1/den
        w, rho = q/(1-q), 1-2*q
        entropy = -q*log(q)-(1-q)*log(1-q)
        clean = (log(2)/26-entropy-1e-9*log(2/(1+w))-30*2**-50*log(1/w))/rho**2
        full = clean-2*1.041/59522-1e-9
        values.append((clean, full))
    assert values[0][0] > .01899 and values[1][1] > .02245
    ceiling = (.007+1.041/59522)/(1-1.041/59522)+1e-9
    assert ceiling < .00703 and ceiling+.004 < .013 < values[0][0]-.004
    q, w = F(1, 1025), F(1, 1024)
    a = (1-q)/32+32*q
    b = 32*(1-q)+q/32
    # Bound the square root by a rational before summing all contours of length >=2.
    x = F(301, 1000000)
    assert 14**2*a**9*b < x*x
    contour = 80*x*x*(4-3*x)/(1-x)**2
    assert contour < F(3, 100000)
    return values, ceiling, float(contour)


def restriction_audits():
    cases = 0
    q = F(1, 4)
    for n in range(2, 6):
        for encoding in range(1 << (n*(n-1)//2)):
            matrix = polar_matrix(n, encoding)
            r = binary_rank(matrix)
            size = 1 << n
            restriction = sum((F(1, 1 << (principal_rank(matrix, j)//2)) for j in range(size)), F(0))/size
            pivot_bound = (1-2*q*q)**((r+3)//4)
            assert restriction <= pivot_bound
            walsh, blurred = noisy_expectations(matrix, encoding % size, q)
            assert sum(map(abs, walsh)) == size*(1 << (r//2))
            assert max(map(abs, blurred)) <= restriction
            cases += 1
    for n in (4, 8, 12):
        complete = [(1 << n)-1 ^ (1 << i) for i in range(n)]
        left = (1 << (n//2))-1
        assert binary_rank(complete) == n
        assert binary_rank([row & left for row in complete[n//2:]]) == 1
    return cases


def noisy_cosets(rng):
    tested = 0
    for variables in range(2, 6):
        for _ in range(26):
            m = variables+3
            rows = [rng.randrange(1, 1 << variables) for _ in range(m)]
            mark = rng.randrange(1, 1 << variables)
            h = rng.getrandbits(m)
            q = F(1, 4)
            polar = polar_matrix(m, rng.getrandbits(m*(m-1)//2))
            linear = rng.getrandbits(m)
            r, rho = binary_rank(polar), 1-2*q
            walsh, blurred = noisy_expectations(polar, linear, q)
            directions = [a for a in range(1 << m) if image(rows, a) == mark]
            spectral = sum((F(walsh[a], 1 << m)*rho**a.bit_count()*(-1)**parity(h & a)
                            for a in directions), F(0))
            direct = F(0)
            for g in range(1 << variables):
                labels = sum(parity(row & g) << i for i, row in enumerate(rows))
                direct += (-1)**parity(mark & g)*blurred[h ^ labels]
            direct /= 1 << variables
            assert direct == spectral
            if directions:
                distance = min(a.bit_count() for a in directions)
                assert abs(direct) <= (1 << (r//2))*rho**distance
                assert abs(direct) <= (1-2*q*q)**((r+3)//4)
            else:
                assert direct == 0
            tested += 1
    return tested


def convolution_and_phase_queries():
    rows = [3, 6, 12]
    mark, variables, q = 9, 4, F(1, 8)
    m = len(rows)
    def law(flip):
        result = [F(0)]*(1 << (m+1))
        for g in range(1 << variables):
            fixed = (parity(mark & g) << m) | sum(parity(row & g) << i for i, row in enumerate(rows))
            for errors in range(1 << m):
                t = errors.bit_count()
                result[fixed ^ errors] += flip**t*(1-flip)**(m-t)/(1 << variables)
        return result
    one = law(q)
    cube = law((1-(1-2*q)**3)/2)
    spectrum = fwht(one)
    assert fwht(cube) == [a**3 for a in spectrum]
    assert max(map(abs, spectrum[1:])) == (1-2*q)**3
    # The whole train parity equals the mark cleanly, and finite BSC multiplies it by rho^3.
    assert spectrum[-1] == (1-2*q)**3
    for labels in range(1 << m):
        phases = [(-1)**parity(z & labels) for z in range(1 << m)]
        recovered = fwht(phases)
        assert recovered[labels] == 1 << m and sum(map(abs, recovered)) == 1 << m
    return len(cube), spectrum[-1]


def adaptive_and_coherent(rng):
    rows = [3, 6, 12, 17, 18]
    mark, h, q = 9, 11, F(1, 3)
    m, size = len(rows), 1 << len(rows)
    functions = [polar_matrix(m, rng.getrandbits(m*(m-1)//2)) for _ in range(4)]
    signs = [[quadratic_sign(f, j, x) for x in range(size)] for j, f in enumerate(functions)]
    directions = [t for t in range(size) if image(rows, t) == mark]
    def moment(values):
        coeff = fwht(values)
        return sum(F(coeff[t], size)*(1-2*q)**t.bit_count()*(-1)**parity(h & t) for t in directions)
    # The second quadratic depends on the first bit. Expand each transcript as a signed indicator.
    actual = [signs[1 if signs[0][x] == 1 else 2][x] for x in range(size)]
    expanded = F(0)
    for first in (0, 1):
        for second in (0, 1):
            tested = [signs[0], signs[1+first]]
            for mask in range(4):
                values = [(-1)**(first*(mask&1)+second*(mask>>1))
                          * (tested[0][x] if mask&1 else 1)*(tested[1][x] if mask&2 else 1)
                          for x in range(size)]
                expanded += F((-1)**second, 4)*moment(values)
    assert expanded == moment(actual)
    # Two queries to a four-entry phase dictionary, with a Hadamard between and after them.
    observable = []
    for x in range(size):
        first = [s[x] for s in signs]
        second = fwht([signs[j][x]*v for j, v in enumerate(fwht(first))])
        assert sum(v*v for v in second) == 64
        observable.append(F(sum((1-2*(j&1))*v*v for j, v in enumerate(second)), 64))
    pairs = F(0)
    for j, k, a, b in product(range(4), repeat=4):
        coefficient = sum((1-2*(v&1))*(-1)**(parity(v & (k ^ b))+parity(j & k)+parity(a & b))
                          for v in range(4))
        if coefficient:
            pairs += F(coefficient, 64)*moment([signs[j][x]*signs[k][x]*signs[a][x]*signs[b][x]
                                                 for x in range(size)])
    assert pairs == moment(observable)
    return expanded, pairs


def genuine_wrapper(rng):
    rows = [3, 6, 12, 9, 10, 5]*3
    seen = set()
    def oracle(prefix, mark):
        seen.add(len(prefix))
        return rng.randrange(2)
    scores = [noisy_trial(rows, 19, 4, rng, oracle) for _ in range(160)]
    assert set(scores) == {-1, 1} and seen == set(range(5))


def printed_noise(rng, decorated):
    return noisy_profile(rng, hidden_problem(rng, decorated, 2))


def reference_probe(reader, active, query, groups):
    graph = nx.Graph(reader.edges[i] for i in active)
    hidden_spin = {}
    for start in graph:
        if start in hidden_spin:
            continue
        hidden_spin[start] = 0
        for a, b in nx.bfs_edges(graph, start):
            zero, one = groups[pair(a, b)]
            hidden_spin[b] = hidden_spin[a] ^ int(len(one) > len(zero))
    assert all(hidden_spin[a] ^ hidden_spin[b] == (len(groups[pair(a, b)][1]) > len(groups[pair(a, b)][0]))
               for a, b in graph.edges)
    u, v = reader.edges[query]
    clean_bit = hidden_spin[u] ^ hidden_spin[v]
    return groups[reader.edges[query]][clean_bit][0], clean_bit


def noisy_profile(rng, instance, repeats=1):
    if type(repeats) is not int or repeats < 1:
        raise ValueError("each training label must receive a positive number of independent reads")
    reader, base, query, masks, groups = instance
    active = list(base)*repeats
    edges = [reader.edges[i] for i in active]
    query, clean_bit = reference_probe(reader, base, query, groups)
    u, v = reader.edges[query]
    site = {v:i for i, v in enumerate(reader.checks.sites)}
    gauge = rng.getrandbits(len(site))
    bundle_shift = {j: sum((gauge >> site[v]) & 1 for v in bundle) % 2
                    for j, bundle in enumerate(reader.bundles)}
    noise = [int(rng.randrange(1025) == 0) for _ in active]
    labels = [((reader.target >> i) & 1) ^ parity(masks[i] & gauge) ^ defect
              for i, defect in zip(active, noise, strict=True)]
    actual = clean_bit ^ parity(masks[query] & gauge)
    assert actual == clean_bit ^ bundle_shift[u] ^ bundle_shift[v]
    w = F(1, 1024)
    records = [(masks[i], label) for i, label in zip(active, labels, strict=True)]
    probability = planar_omitted_probability(records, masks[query], w)
    law = PlanePairLaw(edges, zip(edges, labels, strict=True), w, range(len(reader.bundles)))
    assert probability == law.marginal((u, v))
    wrong = 1-probability if actual else probability
    spins = law.sample(rng)
    raw_spins = {j: bit ^ bundle_shift[j] for j, bit in spins.items()}
    native, word = reader.word(raw_spins)
    assert native == 0 and set(word.values()) <= {0, 1}
    return (len(reader.printed), len(active), sum(noise), actual, float(wrong), native)


if __name__ == "__main__":
    rng = Random(781241)
    print("Noisy clean-score margins, full score, NO ceiling and positive contour bound", constants(), flush=True)
    print("All small alternating principal restrictions", restriction_audits(), flush=True)
    print("Exact gauged biased correlations", noisy_cosets(rng), flush=True)
    print("Exact XOR channel convolution and noiseless parity control", convolution_and_phase_queries(), flush=True)
    print("Adaptive quadratic transcript and coherent dictionary moments", adaptive_and_coherent(rng), flush=True)
    genuine_wrapper(rng)
    for decorated in (False, True):
        print("Hidden print, prior rows, new label flips, clean gauged bit, cold error and native cost",
              printed_noise(rng, decorated), flush=True)
